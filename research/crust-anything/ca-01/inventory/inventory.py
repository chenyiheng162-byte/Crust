#!/usr/bin/env python3
"""Compiler-derived function inventory for the pinned TheAlgorithms/Rust commit.

fetch   download the pinned source and crates (the only step that uses network)
pin     rewrite source-manifest.json from a checkout of the pinned commit
run     verify the inputs, run rustc with driver.rs offline, write inventory.json
check   confirm that a source tree still matches an inventory.json
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = "https://github.com/TheAlgorithms/Rust"
COMMIT = "976f1cdcdab3fab85301c38b28c28e6c5c503e9a"
TOOLCHAIN = "1.97.1"
CRATE = "the_algorithms_rust"
REFERENCE_ACTIVE = 1337  # Blood Anything docs/status.md, TheAlgorithms/Rust row
SCHEMA = "crust-ca01-inventory/1"
NO_NETWORK = "(version 1)(allow default)(deny network*)"


class InventoryError(Exception):
    pass


def sha(data):
    return hashlib.sha256(data).hexdigest()


def normalized(data):
    """Byte offsets from rustc refer to text without BOM and with LF newlines."""
    return data.removeprefix(b"\xef\xbb\xbf").replace(b"\r\n", b"\n")


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def dump(path, value):
    text = json.dumps(value, indent=1, sort_keys=True, ensure_ascii=False) + "\n"
    Path(path).write_bytes(text.encode("utf-8"))


# --- source pin -------------------------------------------------------------

def source_files(source):
    """Every file of the crate that the build may read."""
    source = Path(source)
    found = {p for p in (source / "src").rglob("*") if p.is_file() or p.is_symlink()}
    for name in ("Cargo.toml", "LICENSE", "build.rs"):
        if (source / name).exists():
            found.add(source / name)
    return sorted(p.relative_to(source).as_posix() for p in found)


def verify_source(source, manifest):
    source = Path(source)
    expected = manifest["files"]
    actual = source_files(source)
    if actual != sorted(expected):
        extra, missing = set(actual) - set(expected), set(expected) - set(actual)
        raise InventoryError(f"source file set differs: extra={sorted(extra)[:5]} missing={sorted(missing)[:5]}")
    for name, digest in expected.items():
        path = source / name
        if path.is_symlink() or sha(path.read_bytes()) != digest:
            raise InventoryError(f"source differs from the pin: {name}")


def pin(source, out):
    head = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", source, "status", "--porcelain", "--", "src", "Cargo.toml", "LICENSE"], text=True)
    if head != COMMIT or dirty:
        raise InventoryError("pin needs a clean checkout of the pinned commit")
    files = {n: sha((Path(source) / n).read_bytes()) for n in source_files(source)}
    dump(out, {"repo": REPO, "commit": COMMIT, "files": files})


# --- toolchain and driver ---------------------------------------------------

def sysroot():
    return subprocess.check_output(["rustc", f"+{TOOLCHAIN}", "--print", "sysroot"], text=True).strip()


def rustc_vv(root):
    return subprocess.check_output([f"{root}/bin/rustc", "-Vv"], text=True)


def build_driver(root, out):
    # RUSTC_BOOTSTRAP lets the pinned stable compiler use rustc_private.
    env = dict(os.environ, RUSTC_BOOTSTRAP="1")
    subprocess.run(
        [f"{root}/bin/rustc", "--edition", "2021", "-C", "prefer-dynamic",
         "-C", f"link-arg=-Wl,-rpath,{root}/lib", "-o", str(out), str(HERE / "driver.rs")],
        check=True, env=env,
    )


def clean_env(root, work, cargo_home, **extra):
    """Build scripts see only this environment, never the caller's."""
    env = {
        "PATH": f"{root}/bin:/usr/bin:/bin",
        "HOME": str(work),
        "TMPDIR": str(work),
        "CARGO_HOME": str(cargo_home),
        "RUSTC": f"{root}/bin/rustc",
        "CARGO_BUILD_JOBS": "1",
        "CARGO_NET_OFFLINE": "true",
        "DYLD_LIBRARY_PATH": f"{root}/lib",
        "LD_LIBRARY_PATH": f"{root}/lib",
    }
    env.update(extra)
    return env


def network_guard():
    """Prefix that removes network access, and a name for the log."""
    if sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").exists():
        return ["/usr/bin/sandbox-exec", "-p", NO_NETWORK], "sandbox-exec deny network"
    if sys.platform.startswith("linux") and shutil.which("unshare"):
        probe = subprocess.run(["unshare", "-rn", "true"], capture_output=True)
        if probe.returncode == 0:
            return ["unshare", "-rn"], "unshare -rn"
    return [], "cargo --offline only"


# --- review gate for code that runs at build time ---------------------------

def check_reviewed(cargo, env, crate_dir, review):
    """Refuse to build if unreviewed build scripts or proc macros would run."""
    tree = subprocess.check_output(
        [cargo, "tree", "--offline", "--locked", "-e", "normal,build", "--target", host_of(env),
         "--prefix", "none", "-f", "{p}"], cwd=crate_dir, env=env, text=True)
    built = {(w[0], w[1].lstrip("v")) for w in (line.split() for line in tree.splitlines()) if len(w) > 1}
    meta = json.loads(subprocess.check_output(
        [cargo, "metadata", "--offline", "--locked", "--format-version", "1"], cwd=crate_dir, env=env))
    listed = review["packages"]
    used, packages = [], []
    for package in sorted(meta["packages"], key=lambda p: (p["name"], p["version"])):
        if (package["name"], package["version"]) not in built or package["name"] == CRATE:
            continue
        key = f"{package['name']} {package['version']}"
        kinds = {k for t in package["targets"] for k in t["kind"]}
        runs = sorted(kinds & {"custom-build", "proc-macro"})
        packages.append({"name": package["name"], "version": package["version"],
                         "license": package["license"], "runs_at_build": runs})
        if runs and key not in listed:
            raise InventoryError(f"unreviewed build-time code: {key} ({', '.join(runs)})")
        if key in listed:
            root = Path(package["manifest_path"]).parent
            for name, digest in listed[key]["files"].items():
                if not (root / name).is_file() or sha((root / name).read_bytes()) != digest:
                    raise InventoryError(f"reviewed file changed: {key} {name}")
            used.append(key)
    arch = host_of(env).split("-")[0]
    stale = sorted(k for k in set(listed) - set(used) if arch in listed[k].get("only_on", [arch]))
    if stale:
        raise InventoryError(f"review lists packages that are not built: {stale}")
    return packages


def host_of(env):
    out = subprocess.check_output([env["RUSTC"], "-vV"], env=env, text=True)
    return next(line.split()[1] for line in out.splitlines() if line.startswith("host:"))


# --- turning compiler facts into the inventory ------------------------------

def kind_of(raw):
    if raw["def_kind"] == "Closure":
        return "closure"
    if raw["container"] == "free":
        return "fn"
    if raw["container"] == "trait":
        return "trait-default"
    if raw["container"] == "trait-impl":
        return "trait-impl"
    return "method" if raw["has_self"] else "assoc"


def assemble(report, source):
    """Return (bodies, excluded). Excluded are closures and derived functions."""
    texts = {name: normalized((Path(source) / name).read_bytes()) for name in report["files"]}
    entries = []
    for raw in report["bodies"]:
        snippet = texts[raw["file"]][raw["lo"]:raw["hi"]]
        if not snippet:
            raise InventoryError(f"empty source span for {raw['path']}")
        digest = sha(snippet)
        entry = {
            "id": f"{raw['path']}@{raw['file']}:{raw['line_start']}:{digest[:12]}",
            "path": raw["path"],
            "name": raw["path"].rsplit("::", 1)[-1],
            "kind": kind_of(raw),
            "module": raw["module"],
            # Nameable from outside the crate, so an oracle can call it directly.
            "reachable": raw["reachable"],
            "file": raw["file"],
            "line_start": raw["line_start"],
            "line_end": raw["line_end"],
            "byte_start": raw["lo"],
            "byte_end": raw["hi"],
            "sha256": digest,
            "signature": "" if raw["def_kind"] == "Closure"
            else f"({', '.join(raw['inputs'])}) -> {raw['output']}",
            "inputs": raw["inputs"],
            "output": raw["output"],
            "generic": raw["generic"],
            "const_fn": raw["const"],
            "unsafe": raw["unsafe"],
            "nested": raw["nested"],
            "derived": raw["derived"],
            "expansion": raw["expansion"],
            # The text may contain code that cfg removed; translators must look.
            "cfg_in_text": b"#[cfg" in snippet or b"cfg!(" in snippet,
            "external_calls": raw["external_calls"],
            "unresolved_calls": raw["unresolved_calls"],
            "license": "MIT",
        }
        entries.append((raw, entry))
    ids = [e["id"] for _, e in entries]
    if len(ids) != len(set(ids)):
        raise InventoryError("body ids are not unique")
    by_key = {raw["key"]: entry for raw, entry in entries}
    bodies, excluded = [], []
    for raw, entry in entries:
        callees = [by_key[k] for k in raw["local_calls"] if k in by_key]
        entry["deps"] = sorted(c["id"] for c in callees if not c["derived"])
        entry["derived_calls"] = sorted(c["path"] for c in callees if c["derived"])
        if entry["kind"] == "closure" or entry["derived"]:
            if entry["kind"] == "closure":
                # A closure can also sit in a const or static initializer.
                root = by_key.get(raw["root_key"])
                entry["parent"] = root["id"] if root else ""
            excluded.append(entry)
        else:
            bodies.append(entry)
    return sorted(bodies, key=lambda e: e["id"]), sorted(excluded, key=lambda e: e["id"])


def tally(values):
    out = {}
    for value in values:
        out[value] = out.get(value, 0) + 1
    return out


def count(bodies, excluded, others):
    return {
        "active_bodies": len(bodies),
        "by_kind": tally(e["kind"] for e in bodies),
        "nested": sum(e["nested"] for e in bodies),
        "from_macro_expansion": sum(bool(e["expansion"]) for e in bodies),
        "generic": sum(e["generic"] for e in bodies),
        "excluded_closures": sum(e["kind"] == "closure" and not e["derived"] for e in excluded),
        "excluded_derived": sum(e["derived"] for e in excluded),
        "excluded_derived_debug_fmt": sum(e["derived"] and e["path"].endswith("Debug>::fmt") for e in excluded),
        "non_function_body_owners": others,
        "reference_active": REFERENCE_ACTIVE,
        "minus_reference": len(bodies) - REFERENCE_ACTIVE,
    }


# --- commands ---------------------------------------------------------------

def run(source, out, cargo_home, verbose=True):
    manifest = load(HERE / "source-manifest.json")
    verify_source(source, manifest)
    root = sysroot()
    cargo = f"{root}/bin/cargo"
    guard, guard_name = network_guard()
    with tempfile.TemporaryDirectory(prefix="ca01-inv-") as tmp:
        work = Path(tmp).resolve()
        crate = work / "crate"
        # Only pinned files are copied, so nothing else in the checkout (such as
        # a .cargo/config.toml) can influence the build.
        for name in manifest["files"]:
            (crate / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path(source) / name, crate / name)
        shutil.copyfile(HERE / "Cargo.lock", crate / "Cargo.lock")
        driver = work / "driver"
        build_driver(root, driver)
        raw_path = work / "raw.json"
        env = clean_env(root, work, Path(cargo_home).resolve(), RUSTC_WORKSPACE_WRAPPER=str(driver),
                        CA01_CRATE=CRATE, CA01_REPORT=str(raw_path), CA01_SYSROOT=root)
        dependencies = check_reviewed(cargo, env, crate, load(HERE / "reviewed-code.json"))
        subprocess.run(guard + [cargo, "check", "--lib", "--offline", "--locked", "--quiet",
                                "--target-dir", str(work / "target")], cwd=crate, env=env, check=True)
        if not raw_path.is_file():
            raise InventoryError("the driver did not see the library crate")
        report = load(raw_path)
        unknown = sorted(set(report["files"]) - set(manifest["files"]))
        if unknown:
            raise InventoryError(f"compiler read files outside the pin: {unknown}")
        bodies, excluded = assemble(report, crate)
        host = host_of(env)
    verify_source(source, manifest)  # unchanged while we were reading it
    inventory = {
        "schema": SCHEMA,
        "source": {"repo": REPO, "commit": COMMIT, "license": "MIT",
                   "manifest_sha256": sha((HERE / "source-manifest.json").read_bytes())},
        "toolchain": {"rustc_vv": rustc_vv(root), "target": host, "features": report["features"],
                      "profile": "cargo check --lib (dev profile, debug_assertions on, no cfg(test))",
                      "cfg": report["cfg"], "cargo_lock_sha256": sha((HERE / "Cargo.lock").read_bytes())},
        "producer": {n: sha((HERE / n).read_bytes()) for n in ("driver.rs", "inventory.py", "reviewed-code.json")},
        "dependencies": dependencies,
        "source_files": {n: manifest["files"][n] for n in report["files"]},
        "counts": count(bodies, excluded, report["other_body_owners"]),
        "bodies": bodies,
        "excluded": excluded,
    }
    dump(out, inventory)
    if verbose:
        print(f"network: {guard_name}")
        print(f"active bodies: {len(bodies)} (reference {REFERENCE_ACTIVE}); excluded: {len(excluded)}")
    return inventory


def check(source, inventory):
    """Raise if any compiled file or body text changed since the inventory."""
    data = load(inventory)
    texts = {}
    for name, digest in data["source_files"].items():
        raw = (Path(source) / name).read_bytes()
        if sha(raw) != digest:
            raise InventoryError(f"source differs from the inventory: {name}")
        texts[name] = normalized(raw)
    for body in data["bodies"] + data["excluded"]:
        if sha(texts[body["file"]][body["byte_start"]:body["byte_end"]]) != body["sha256"]:
            raise InventoryError(f"body hash mismatch: {body['id']}")


def fetch(source, cargo_home):
    source = Path(source)
    if not source.exists():
        subprocess.run(["git", "init", "-q", str(source)], check=True)
        subprocess.run(["git", "-C", str(source), "fetch", "-q", "--depth", "1", REPO, COMMIT], check=True)
        subprocess.run(["git", "-C", str(source), "checkout", "-q", "FETCH_HEAD"], check=True)
    verify_source(source, load(HERE / "source-manifest.json"))
    root = sysroot()
    with tempfile.TemporaryDirectory(prefix="ca01-fetch-") as tmp:
        crate = Path(tmp) / "crate"
        shutil.copytree(source / "src", crate / "src")
        shutil.copyfile(source / "Cargo.toml", crate / "Cargo.toml")
        shutil.copyfile(HERE / "Cargo.lock", crate / "Cargo.lock")
        env = dict(os.environ, CARGO_HOME=str(Path(cargo_home).resolve()), RUSTC=f"{root}/bin/rustc")
        subprocess.run([f"{root}/bin/cargo", "fetch", "--locked"], cwd=crate, env=env, check=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["fetch", "pin", "run", "check"])
    parser.add_argument("--source", required=True, help="checkout of the pinned commit")
    parser.add_argument("--cargo-home", help="cargo home that holds the fetched crates")
    parser.add_argument("--inventory", default=str(HERE.parent / "inventory.json"))
    args = parser.parse_args(argv)
    try:
        if args.command in ("fetch", "run") and not args.cargo_home:
            raise InventoryError("--cargo-home is required")
        if args.command == "fetch":
            fetch(args.source, args.cargo_home)
        elif args.command == "pin":
            pin(args.source, HERE / "source-manifest.json")
        elif args.command == "run":
            run(args.source, args.inventory, args.cargo_home)
        else:
            check(args.source, args.inventory)
            print("source matches the inventory")
    except (InventoryError, subprocess.CalledProcessError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
