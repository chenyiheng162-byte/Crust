#!/usr/bin/env python3
"""Run the PQ key registry's deployed bytes in LiteSVM and the Lean `Processor.process` on the same
transactions, and compare every outcome.

Usage: python3 scripts/check_registry_refinement.py [--elf FILE] [--random N] [--seed N]
                                                    [--mutants] [--write | --check]

`formal/PqRegistry/Refinement.lean` proves that `Processor.process` agrees with `Model.step`. That
`Processor.process` is a faithful copy of `processor.rs` is not proved. This script tests it, with
the inputs the model cannot express: malformed data, zero to four accounts, balances up to 2^64 - 1,
repeated accounts, and record accounts that hold damaged data or belong to someone else.

It compares the exact error (a custom code and a ProgramError are different), or the owner, data and
balance of both accounts. The runtime may also refuse what the program itself allows. Those cases
must match a reason in REASONS; anything else fails the run.

--mutants also changes the Lean copy in a temporary directory, one edit at a time. For each edit the
comparison must fail, and so must the proof.

Without --elf it reads the program from mainnet with two getAccountInfo calls. It sends nothing.
Needs elan and `pip install solders==0.29.0`. Signatures are not checked, so that the authorities
of vectors/pq-key-registry-v1.json, whose keys nobody has, can sign.
"""
import argparse
import base64
import hashlib
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from collections import Counter
from pathlib import Path

import solders
from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.litesvm import LiteSVM
from solders.message import Message
from solders.pubkey import Pubkey
from solders.transaction import Transaction

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
RECEIPT = ROOT / "receipts/registry-refinement-litesvm.json"
PROGRAM = Pubkey.from_string("4Qsunqiug2kSojoMWPPtnfShe7U3M3KiWmnBWPBrDkig")
ELF_SHA256 = "b0808be9a05a93c75ba270f90b47245cacabec06a1d10edfdf101de00fe7855d"
RPC = "https://api.mainnet-beta.solana.com"
SYSTEM = Pubkey.default()
OTHER = Pubkey(b"\x07" * 32)  # some other program
WRONG = Pubkey(b"\x05" * 32)  # not a record address
PAYER = Pubkey(b"\x09" * 32)
SLOT, TOP = 5000, 2**64 - 1
CODES = ("NoKeys TooManyKeys DuplicateScheme SchemesNotSorted UnknownScheme BadKeyLength InvalidInstructionData "
         "InvalidAccountData AlreadyRegistered NotRegistered MissingAuthoritySignature AuthorityMismatch "
         "WrongRecordAddress InsufficientDeposit").split()
PROGRAM_ERRORS = ("NotEnoughAccountKeys", "IncorrectProgramId", "InvalidAccountData", "ArithmeticOverflow")

# Why the runtime may refuse what the program's own code allows.
REASONS = {
    "rent-rule": "An account would be left with some lamports, but fewer than the rent-exempt minimum for its size. "
                 "The runtime then refuses the whole transaction.",
    "authority-has-data": "The authority is a system account that holds data, for example a durable nonce account. "
                          "The System Program takes no lamports from such an account.",
    "authority-not-system": "The authority belongs to another program, so the System Program cannot take its lamports.",
}


# --- the program --------------------------------------------------------------
def fetch():
    def account(key):
        body = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo", "params": [str(key), {"encoding": "base64"}]}
        request = urllib.request.Request(RPC, json.dumps(body).encode(), {"content-type": "application/json"})
        with urllib.request.urlopen(request, timeout=60) as reply:
            return base64.b64decode(json.load(reply)["result"]["value"]["data"][0])
    return account(Pubkey(account(PROGRAM)[4:36]))[45:]


class Runtime:
    def __init__(self, elf):
        self.vm = LiteSVM().with_sigverify(False).with_transaction_history(0)
        self.vm.add_program(PROGRAM, elf)
        self.vm.warp_to_slot(SLOT)
        self.deposit = self.vm.minimum_balance_for_rent_exemption(120)
        self.floor = self.vm.minimum_balance_for_rent_exemption(0)

    def account(self, key):
        a = self.vm.get_account(key)
        return (a.lamports, bytes(a.data), a.owner) if a and a.lamports else (0, b"", SYSTEM)

    def run(self, case):
        for key, (lamports, data, owner) in ((case["record"], case["record_account"]),
                                             (case["authority"], case["authority_account"]),
                                             (PAYER, (10**12, b"", SYSTEM))):
            self.vm.set_account(key, Account(lamports, data, owner, False, 0))
        metas = [AccountMeta(*m) for m in case["metas"]]
        message = Message.new_with_blockhash([Instruction(PROGRAM, d, metas) for d in case["data"]], PAYER,
                                             self.vm.latest_blockhash())
        before = self.account(case["authority"]), self.account(case["record"])
        result = self.vm.send_transaction(Transaction.new_unsigned(message))
        after = self.account(case["authority"]), self.account(case["record"])
        if hasattr(result, "err"):
            if after != before:
                raise SystemExit("FAILED: a refused transaction changed an account: %s" % case["name"])
            return self.error(result.err(), result.meta().logs())
        return "ok " + ";".join("%s:%s:%d" % (bytes(owner).hex(), data.hex() or "-", lamports)
                                for lamports, data, owner in after)

    @staticmethod
    def error(err, logs):
        index, inner = getattr(err, "index", None), getattr(err, "err", None)
        if inner is None:
            return "refused - " + str(err).rsplit(".", 1)[-1]
        # A code from the System Program must not be read as one of the registry's codes.
        for text in logs:
            if re.match(r"Program 1{32} failed", text):
                return "refused %d System Program: " % index + re.sub(r"^.* failed: ", "", text)
        code = getattr(inner, "code", None)
        if code is not None:
            return "error %d Custom:%s" % (index, CODES[code])
        name = str(inner).rsplit(".", 1)[-1]
        return "%s %d %s" % ("error" if name in PROGRAM_ERRORS else "refused", index, name)


# --- cases --------------------------------------------------------------------
def build(name, authority, data, lamports, held, stored=None, flags=(True,) * 3, accounts=3, record=None,
          system=SYSTEM, authority_account=(b"", SYSTEM), record_account=None, same=False):
    """`stored` is record data to plant. `flags`: authority signed, authority writable, record writable."""
    derived = Pubkey.find_program_address([b"pq-key-registry", bytes(authority)], PROGRAM)[0]
    record = record or derived
    if record_account is None:
        record_account = (stored, PROGRAM) if stored is not None else (b"", SYSTEM)
    if lamports == 0:
        authority_account = (b"", SYSTEM)  # an account without lamports does not exist
    signed, writable, record_writable = flags
    metas = [(authority, signed, writable), (authority, signed, writable) if same else (record, False, record_writable),
             (system, False, False), (OTHER, False, False)][:accounts]
    return {"name": name, "authority": authority, "record": record, "derived": derived, "data": data, "metas": metas,
            "authority_account": (lamports, *authority_account), "record_account": (held, *record_account)}


def lean_line(case, deposit):
    account = lambda k, a: "%s:%s:%s:%d" % (bytes(k).hex(), bytes(a[2]).hex(), a[1].hex() or "-", a[0])  # noqa: E731
    return " ".join((
        bytes(PROGRAM).hex(), bytes(SYSTEM).hex(), bytes(case["derived"]).hex(), str(deposit), str(SLOT),
        account(case["authority"], case["authority_account"]) + ";" + account(case["record"], case["record_account"]),
        ";".join("%s:%d:%d" % (bytes(k).hex(), s, w) for k, s, w in case["metas"]) or "none",
        ",".join(d.hex() or "-" for d in case["data"])))


def load_vectors():
    vectors = json.loads((ROOT / "vectors/pq-key-registry-v1.json").read_text(encoding="utf-8"))
    return [{"name": c["name"], "authority": Pubkey(bytes.fromhex(c["authority_hex"])),
             "stored": bytes.fromhex(c["record"]["bytes_hex"]),
             **{k: bytes.fromhex(c[k + "_data_hex"]) for k in ("register", "replace", "remove")}}
            for c in vectors["cases"]], [bytes.fromhex(i["hex"]) for i in vectors["invalid_instruction_data_hex"]]


def malformed(v):
    """Every length of a register, and lists that are wrong in one way each."""
    register = v["register"]
    for n in range(len(register)):
        yield register[:n]
    for tag in range(256):
        if tag not in (0, 1):
            yield bytes([tag]) + register[1:]
        yield bytes([tag])
    for n in range(256):
        yield register[:33] + bytes([n]) + register[34:]
    word = lambda *ids: b"".join(i.to_bytes(2, "little") for i in ids)  # noqa: E731
    for ids in ((), (1, 1), (16, 1), (0x20, 0x10), (1, 16, 17, 32), (2,), (0xFFFF,), (0x0100,), (0x1000,), (1, 2, 1),
                (1,) * 8, (1,) * 9, (1, 16, 17, 32, 32), (2,) * 128, (1,) * 255):
        for tag in (0, 1):
            yield bytes([tag]) + register[1:33] + bytes([len(ids)]) + word(*ids)
            yield bytes([tag]) + register[1:33] + bytes([len(ids)]) + word(*ids) + b"\0"


def damaged(stored):
    """Record data that `RegistryRecord::unpack` must refuse, and some it accepts."""
    for i in range(0, 120):
        yield stored[:i] + bytes([stored[i] ^ 1]) + stored[i + 1:]
    yield from (b"", stored[:119], stored + b"\0", bytes(120), b"\xff" * 120)


def named_cases(vm):
    vectors, invalid = load_vectors()
    rent, floor, rich = vm.deposit, vm.floor, 10**10
    kinds = ("register", "replace", "remove")
    for v in vectors:
        who, stored = v["authority"], v["stored"]
        def go(name, sequence, *args, **kwargs):
            return build("%s: %s" % (v["name"], name), who, [v[s] for s in sequence.split()], *args, **kwargs)
        # Account lists of every length, with every combination of flags, on both states.
        for n in range(5):
            for bits in range(8):
                flags = tuple(bool(bits >> i & 1) for i in range(3))
                for kind in kinds:
                    for held, data in ((0, None), (rent, stored)):
                        for record in (None, WRONG):
                            for system in (SYSTEM, OTHER):
                                yield go("%s, %d accounts, flags %s" % (kind, n, flags), kind, rich, held,
                                         data if record is None else None, flags, n, record, system)
        for kind in kinds:
            for n in (2, 3):
                yield go(kind + ", the authority is also account 1", kind, rich, rent, stored, accounts=n, same=True)
        # Decoding comes before the account checks.
        for data in invalid + [v["register"][:-1], b""]:
            for n in range(4):
                yield build("%s: invalid data, %d accounts" % (v["name"], n), who, [data], rich, 0,
                            flags=(False,) * 3, accounts=n)
        # u64 edges. The sum of both balances is what Remove computes.
        for a, r in ((TOP - rent, rent), (TOP - rent + 1, rent), (TOP, rent), (rich, TOP - rich), (rich, TOP - rich + 1),
                     (TOP, TOP), (2**63, 2**63), (2**63, 2**63 - 1), (0, TOP), (1, TOP), (0, rent)):
            yield go("remove, balances %d and %d" % (a, r), "remove", a, r, stored)
            yield go("register, balances %d and %d" % (a, r), "register", a, r)
            yield go("replace, balances %d and %d" % (a, r), "replace", a, r, stored)
        for held in (0, 1, floor, rent - 1, rent, rent + 1, 2**32, 2**63, TOP):
            for spare in (-1, 0, 1, floor):
                need = max(0, rent - held) + spare
                if need >= 0:
                    yield go("register, record holds %d, authority %+d" % (held, spare), "register", need, held)
        for sequence in ("register replace remove register", "remove register", "register register", "remove remove",
                         "remove register remove", "replace remove replace"):
            yield go(sequence, sequence, rich, 0)
            yield go(sequence + ", registered", sequence, rich, rent, stored)
        # States outside `RecOk`: here the copy is tested, the theorem says nothing.
        for owner in (OTHER, SYSTEM):
            for data in (b"", b"\0", stored):
                for kind in kinds:
                    yield go("%s, record address planted" % kind, kind, rich, rent, record_account=(data, owner))
        for account in ((bytes(80), SYSTEM), (b"", OTHER)):
            for kind in kinds:
                for held, data in ((0, None), (rent - 1, None), (rent, None), (rent, stored)):
                    yield go("%s, unusual authority" % kind, kind, rich, held, data, authority_account=account)
    v = vectors[0]
    for data in malformed(v):
        yield build("malformed data", v["authority"], [data], rich, 0)
        yield build("malformed data, no accounts", v["authority"], [data], rich, 0, accounts=0)
    for data in damaged(v["stored"]):
        for kind in kinds:
            # enough lamports for any of these sizes, so that the rent rule stays out of the way
            yield build("damaged record, " + kind, v["authority"], [v[kind]], rich, 2 * rent, data)


def random_cases(vm, n, seed):
    rng, (vectors, _) = random.Random(seed), load_vectors()
    rent, floor = vm.deposit, vm.floor
    points = (0, 1, floor, rent, rent, 2 * rent, 10**10, 2**63, TOP - rent, TOP)

    def near():
        return min(TOP, max(0, rng.choice(points) + rng.choice((-1, 0, 0, 1, rng.randrange(-10**6, 10**6)))))

    def spoil(data):
        roll = rng.random()
        if roll < .7:
            return data
        if roll < .8:
            return data[:rng.randrange(len(data) + 1)]
        if roll < .85:
            return data + rng.randbytes(rng.randrange(1, 4))
        i = rng.randrange(len(data))
        return data[:i] + rng.randbytes(1) + data[i + 1:]

    for i in range(n):
        v = rng.choice(vectors)
        stored = rng.choice([None, v["stored"], v["stored"], spoil(v["stored"])])
        held = max(rent, near()) if stored is not None else near()
        yield build("random %d" % i, v["authority"],
                    [spoil(v[rng.choice(("register", "replace", "remove"))]) for _ in range(rng.randrange(1, 5))],
                    near(), held, stored, tuple(rng.random() < .95 for _ in range(3)),
                    rng.choice((0, 1, 2, 2, 3, 3, 3, 3, 3, 4)), WRONG if rng.random() < .03 else None,
                    OTHER if rng.random() < .05 else SYSTEM,
                    rng.choice([(b"", SYSTEM)] * 12 + [(bytes(80), SYSTEM), (b"", OTHER)]), same=rng.random() < .02)


# --- comparison ---------------------------------------------------------------
def reason(case, lean, real, vm):
    """The key in REASONS for this difference, or None if it has no accepted reason."""
    if not real.startswith("refused "):
        return None
    # The runtime must stop first: `process` accepts, or it fails at a later instruction.
    index = real.split()[1]
    if not (lean.startswith("ok ") or index != "-" and int(lean.split()[1]) > int(index)):
        return None
    _, data, owner = case["authority_account"]
    if data and owner == SYSTEM and real.endswith("System Program: invalid program argument"):
        return "authority-has-data"
    if owner != SYSTEM and "spent from the balance of an account it does not own" in real:
        return "authority-not-system"
    if index == "-" and "InsufficientFundsForRent" in real:
        for account in lean[3:].split(";"):
            _, data, lamports = account.split(":")
            size = 0 if data == "-" else len(data) // 2
            if 0 < int(lamports) < vm.vm.minimum_balance_for_rent_exemption(size):
                return "rent-rule"
    return None


def lean(lines, formal=FORMAL):
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("".join(text + "\n" for text in lines))
        f.flush()
        done = subprocess.run(["lake", "exe", "registry_process", f.name], cwd=formal, text=True, capture_output=True)
    if done.returncode:
        sys.exit("FAILED: lake exe registry_process\n" + done.stdout[-2000:] + done.stderr[-2000:])
    out = done.stdout.splitlines()
    assert len(out) == len(lines)
    return out


# One edit each. The comparison and the proof must both notice.
MUTANTS = {
    "account list before decoding": (
        "  match unpackIx data with\n  | .error e => .error (.custom e)\n  | .ok ix =>\n    match accounts with",
        "  match unpackIx data with\n  | .error e => if accounts.length < 2 then .error .notEnoughAccountKeys "
        "else .error (.custom e)\n  | .ok ix =>\n    match accounts with"),
    "wrapping add in Remove": ("  if a.toNat + b.toNat < 2 ^ 64 then some (a + b) else none", "  some (a + b)"),
    "wrapping sub in the top-up": ("if a < b then 0 else a - b", "a - b"),
    "missing system account seen as a wrong one": (
        "  | [] => .error .notEnoughAccountKeys\n  | system", "  | [] => .error .incorrectProgramId\n  | system"),
    "read-only authority reported as Custom(7)": (
        "    else if authority.writable = false then .error .invalidAccountData",
        "    else if authority.writable = false then .error (.custom .invalidAccountData)"),
    "Remove keeps the owner": ("{ owner := env.systemId, data := [], lamports := 0 }",
                               "{ owner := env.programId, data := [], lamports := 0 }"),
    "read-only record not refused": ("else if record.writable = false then .error .invalidAccountData\n", ""),
}


def mutants(cases, lines, real, vm):
    found = {}
    for name, (old, new) in MUTANTS.items():
        with tempfile.TemporaryDirectory() as tmp:
            formal = Path(tmp) / "formal"
            shutil.copytree(FORMAL, formal)
            path = formal / "PqRegistry/Processor.lean"
            text = path.read_text(encoding="utf-8")
            if text.count(old) != 1:
                sys.exit("FAILED: cannot apply: " + name)
            path.write_text(text.replace(old, new), encoding="utf-8")
            proof = subprocess.run(["lake", "build", "PqRegistry.Refinement"], cwd=formal, capture_output=True, text=True)
            built = "Built PqRegistry.Processor" in proof.stdout
            if proof.returncode == 0 or not built or "PqRegistry/Refinement.lean" not in proof.stdout:
                sys.exit("FAILED: the proof did not notice: %s\n%s" % (name, proof.stdout[-2000:]))
            wrong = sum(a != r and reason(c, a, r, vm) is None for c, a, r in zip(cases, lean(lines, formal), real))
        if not wrong:
            sys.exit("FAILED: the comparison did not notice: " + name)
        found[name] = wrong
        print("mutant: %s: proof fails, %d outcomes differ" % (name, wrong))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", type=Path)
    parser.add_argument("--random", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--mutants", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="write " + str(RECEIPT.relative_to(ROOT)))
    group.add_argument("--check", action="store_true", help="compare with that file")
    args = parser.parse_args()
    if (args.write or args.check) and not args.mutants:
        parser.error("the receipt includes the mutants: add --mutants")

    elf = args.elf.read_bytes() if args.elf else fetch()
    if hashlib.sha256(elf).hexdigest() != ELF_SHA256:
        sys.exit("FAILED: these are not the pinned program bytes")
    vm = Runtime(elf)
    named = list(named_cases(vm))
    cases = named + list(random_cases(vm, args.random, args.seed))
    lines = [lean_line(c, vm.deposit) for c in cases]
    real, ours = [vm.run(c) for c in cases], lean(lines)

    refused, examples, outcomes = Counter(), {}, Counter()
    for case, text, a, r in zip(cases, lines, ours, real):
        if a == r:
            outcomes["ok" if a.startswith("ok ") else a.split()[2]] += 1
            continue
        why = reason(case, a, r, vm)
        if why is None:
            sys.exit("FAILED: %s\n  lean    %s\n  runtime %s\n  %s" % (case["name"], a, r, text))
        refused[why] += 1
        examples.setdefault(why, {"case": case["name"], "lean": a, "runtime": r, "input": text})
    print("%d named and %d random transactions, %d equal" % (len(named), args.random, sum(outcomes.values())))
    for name, count in sorted(outcomes.items()):
        print("  %-34s %d" % (name, count))
    for why, count in sorted(refused.items()):
        print("refused by the runtime: %-22s %d" % (why, count))
    unseen = {"Custom:" + c for c in CODES if c != "BadKeyLength"} | {"ok", *PROGRAM_ERRORS}
    if unseen := unseen - set(outcomes):
        sys.exit("FAILED: no case reaches %s" % sorted(unseen))
    noticed = mutants(cases, lines, real, vm) if args.mutants else {}

    receipt = {
        "program": {"id": str(PROGRAM), "sha256": ELF_SHA256, "bytes": len(elf)},
        "runtime": "LiteSVM in solders " + solders.__version__, "slot": SLOT, "deposit": vm.deposit,
        "named_cases": len(named), "random_cases": args.random, "seed": args.seed,
        "equal": dict(sorted(outcomes.items())),
        "refused_by_the_runtime": {why: {"count": refused[why], "reason": REASONS[why], "example": examples[why]}
                                   for why in sorted(refused)},
        "mutants_noticed": noticed,
        "inputs_sha256": hashlib.sha256("\n".join(lines).encode()).hexdigest(),
        "runtime_outcomes_sha256": hashlib.sha256("\n".join(real).encode()).hexdigest(),
    }
    text = json.dumps(receipt, indent=2) + "\n"
    if args.write:
        RECEIPT.write_text(text, encoding="utf-8")
    if args.check and RECEIPT.read_text(encoding="utf-8") != text:
        sys.exit("FAILED: the results differ from " + str(RECEIPT.relative_to(ROOT)))
    print("PASS")


if __name__ == "__main__":
    main()
