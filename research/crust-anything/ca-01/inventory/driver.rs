// A small rustc driver that prints the function bodies rustc itself sees after
// cfg resolution and macro expansion. It reports facts only; inventory.py
// hashes, sorts and counts them. No dependencies outside the compiler.
//
// Built against the pinned toolchain's rustc-dev component. Used either directly
// (driver <rustc args>) or as RUSTC_WORKSPACE_WRAPPER under `cargo check`.
#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{walk_expr, Visitor};
use rustc_hir::{Expr, ExprKind};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::Span;
use std::collections::{BTreeMap, BTreeSet};

/// Minimal JSON writer, so that the driver needs no third-party crate.
fn js(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn list<I: IntoIterator<Item = String>>(items: I) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(","))
}

fn path_of(tcx: TyCtxt<'_>, id: DefId) -> String {
    with_no_trimmed_paths!(tcx.def_path_str(id))
}

#[derive(Default)]
struct Calls {
    local: BTreeSet<u32>,
    external: BTreeSet<String>,
    unresolved: BTreeSet<String>,
}

struct CallVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    results: &'tcx ty::TypeckResults<'tcx>,
    env: ty::TypingEnv<'tcx>,
    calls: &'a mut Calls,
}

impl<'tcx> CallVisitor<'_, 'tcx> {
    fn record(&mut self, callee: DefId, args: ty::GenericArgsRef<'tcx>) {
        // Some overloaded operators record a method without its full argument
        // list; resolving those would be a compiler panic.
        if args.len() != self.tcx.generics_of(callee).count() {
            self.calls.unresolved.insert(path_of(self.tcx, callee));
            return;
        }
        let args = self.tcx.erase_and_anonymize_regions(args);
        let resolved = match ty::Instance::try_resolve(self.tcx, self.env, callee, args) {
            Ok(Some(instance)) => Some(instance.def_id()),
            _ => None,
        };
        // A trait method that cannot be pinned to one impl stays unresolved.
        if resolved.is_none() && self.tcx.trait_of_assoc(callee).is_some() {
            self.calls.unresolved.insert(path_of(self.tcx, callee));
            return;
        }
        let target = resolved.unwrap_or(callee);
        match target.as_local() {
            Some(local) if matches!(self.tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn) => {
                self.calls.local.insert(local.local_def_index.as_u32());
            }
            Some(local) if self.tcx.def_kind(local) == DefKind::Closure => {}
            Some(_) => {}
            None => {
                self.calls.external.insert(path_of(self.tcx, target));
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for CallVisitor<'_, 'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::Path(ref qpath) => {
                if let Res::Def(DefKind::Fn | DefKind::AssocFn, id) =
                    self.results.qpath_res(qpath, expr.hir_id)
                {
                    let args = self.results.node_args(expr.hir_id);
                    self.record(id, args);
                }
            }
            // Method calls and overloaded operators.
            _ => {
                if let Some(id) = self.results.type_dependent_def_id(expr.hir_id) {
                    let args = self.results.node_args(expr.hir_id);
                    self.record(id, args);
                }
            }
        }
        walk_expr(self, expr);
    }
}

/// True if the item, or anything that encloses it, is a derived impl.
fn is_derived(tcx: TyCtxt<'_>, id: DefId) -> bool {
    let mut current = Some(id);
    while let Some(def) = current {
        if matches!(tcx.def_kind(def), DefKind::Impl { .. }) && tcx.is_automatically_derived(def) {
            return true;
        }
        current = tcx.opt_parent(def);
    }
    false
}

/// (file, byte range, first line, last line) of a span in a local source file.
fn location(tcx: TyCtxt<'_>, span: Span) -> Option<(String, u32, u32, usize, usize)> {
    let map = tcx.sess.source_map();
    let lo = map.lookup_byte_offset(span.lo());
    let hi = map.lookup_byte_offset(span.hi());
    let file = match &lo.sf.name {
        rustc_span::FileName::Real(real) => real.local_path()?.to_string_lossy().into_owned(),
        _ => return None,
    };
    // Only files of the crate under inventory, always as relative paths.
    if std::path::Path::new(&file).is_absolute() || lo.sf.start_pos != hi.sf.start_pos {
        return None;
    }
    let first = map.lookup_char_pos(span.lo()).line;
    let last = map.lookup_char_pos(span.hi()).line;
    Some((file, lo.pos.0, hi.pos.0, first, last))
}

fn report(tcx: TyCtxt<'_>) -> String {
    let owners: Vec<LocalDefId> = tcx.hir_body_owners().collect();

    // Calls made inside a closure belong to the enclosing function.
    let mut calls: BTreeMap<u32, Calls> = BTreeMap::new();
    for &local in &owners {
        if !matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
            continue;
        }
        let root = tcx.typeck_root_def_id(local.to_def_id()).expect_local();
        let entry = calls.entry(root.local_def_index.as_u32()).or_default();
        let mut visitor = CallVisitor {
            tcx,
            results: tcx.typeck(local),
            env: ty::TypingEnv::post_analysis(tcx, root.to_def_id()),
            calls: entry,
        };
        visitor.visit_expr(tcx.hir_body_owned_by(local).value);
    }

    let mut bodies = Vec::new();
    let mut others: BTreeMap<String, usize> = BTreeMap::new();
    for &local in &owners {
        let id = local.to_def_id();
        let kind = tcx.def_kind(local);
        if !matches!(kind, DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
            *others.entry(format!("{kind:?}")).or_default() += 1;
            continue;
        }
        let hir_id = tcx.local_def_id_to_hir_id(local);
        let full = tcx.hir_span_with_body(hir_id);
        // Text written in a local macro is reported where it is written; text
        // coming from elsewhere is reported at the invocation.
        let (loc, at_callsite) = match location(tcx, full) {
            Some(loc) => (loc, false),
            None => (
                location(tcx, full.source_callsite()).expect("body without a local source"),
                true,
            ),
        };
        let expansion = if full.from_expansion() {
            full.ctxt().outer_expn_data().kind.descr()
        } else {
            String::new()
        };

        let container = match kind {
            DefKind::AssocFn => match tcx.def_kind(tcx.parent(id)) {
                DefKind::Trait => "trait",
                DefKind::Impl { of_trait: true } => "trait-impl",
                _ => "inherent-impl",
            },
            _ => "free",
        };
        let has_self = kind == DefKind::AssocFn && tcx.associated_item(id).is_method();
        let nested = tcx.opt_parent(id).is_some_and(|p| {
            matches!(tcx.def_kind(p), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
        });

        let (mut inputs, mut output, mut generic, mut is_const, mut is_unsafe) =
            (Vec::new(), String::new(), false, false, false);
        if kind != DefKind::Closure {
            let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
            with_no_trimmed_paths!({
                inputs = sig.inputs().iter().map(|t| t.to_string()).collect();
                output = sig.output().to_string();
            });
            generic = tcx.generics_of(id).requires_monomorphization(tcx);
            is_const = tcx.is_const_fn(id);
            is_unsafe = tcx.hir_fn_sig_by_hir_id(hir_id).is_some_and(|s| s.header.is_unsafe());
        }

        let index = local.local_def_index.as_u32();
        let empty = Calls::default();
        let c = calls.get(&index).unwrap_or(&empty);
        let parent_fn = if kind == DefKind::Closure {
            tcx.typeck_root_def_id(id).expect_local().local_def_index.as_u32() as i64
        } else {
            -1
        };
        let module = path_of(tcx, tcx.parent_module(hir_id).to_def_id());
        let reachable = tcx.effective_visibilities(()).is_reachable(local);
        bodies.push(format!(
            "{{\"module\":{},\"reachable\":{reachable},\"key\":{index},\"path\":{},\"def_kind\":{},\"container\":{},\"has_self\":{has_self},\
             \"nested\":{nested},\"derived\":{},\"expansion\":{},\"at_callsite\":{at_callsite},\
             \"file\":{},\"lo\":{},\"hi\":{},\"line_start\":{},\"line_end\":{},\
             \"inputs\":{},\"output\":{},\"generic\":{generic},\"const\":{is_const},\"unsafe\":{is_unsafe},\
             \"root_key\":{parent_fn},\"local_calls\":{},\"external_calls\":{},\"unresolved_calls\":{}}}",
            js(&module),
            js(&path_of(tcx, id)),
            js(&format!("{kind:?}")),
            js(container),
            is_derived(tcx, id),
            js(&expansion),
            js(&loc.0),
            loc.1,
            loc.2,
            loc.3,
            loc.4,
            list(inputs.iter().map(|s: &String| js(s))),
            js(&output),
            list(c.local.iter().map(|k| k.to_string())),
            list(c.external.iter().map(|s| js(s))),
            list(c.unresolved.iter().map(|s| js(s))),
        ));
    }

    // Every local source file the compiler actually read for this crate.
    let mut files = BTreeSet::new();
    for file in tcx.sess.source_map().files().iter() {
        if file.cnum != rustc_hir::def_id::LOCAL_CRATE {
            continue;
        }
        if let rustc_span::FileName::Real(real) = &file.name {
            if let Some(path) = real.local_path() {
                if !path.is_absolute() {
                    files.insert(path.to_string_lossy().into_owned());
                }
            }
        }
    }

    let mut features = BTreeSet::new();
    let mut cfg = BTreeSet::new();
    for (name, value) in tcx.sess.config.iter() {
        let text = match value {
            Some(v) => format!("{name}=\"{v}\""),
            None => name.to_string(),
        };
        if name.as_str() == "feature" {
            if let Some(v) = value {
                features.insert(v.to_string());
            }
        }
        cfg.insert(text);
    }

    format!(
        "{{\"bodies\":{},\"other_body_owners\":{{{}}},\"files\":{},\"features\":{},\"cfg\":{}}}",
        list(bodies),
        others.iter().map(|(k, v)| format!("{}:{v}", js(k))).collect::<Vec<_>>().join(","),
        list(files.iter().map(|s| js(s))),
        list(features.iter().map(|s| js(s))),
        list(cfg.iter().map(|s| js(s))),
    )
}

struct Inventory {
    out: Option<std::path::PathBuf>,
}

impl Callbacks for Inventory {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if let Some(out) = &self.out {
            tcx.dcx().abort_if_errors();
            std::fs::write(out, report(tcx)).expect("writing the report");
        }
        Compilation::Continue
    }
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    // As a cargo wrapper the first argument is the path of the real rustc.
    if args.get(1).is_some_and(|a| a.ends_with("rustc")) {
        args.remove(0);
    }
    if let Ok(sysroot) = std::env::var("CA01_SYSROOT") {
        if !args.iter().any(|a| a.starts_with("--sysroot")) {
            args.push(format!("--sysroot={sysroot}"));
        }
    }
    let wanted = std::env::var("CA01_CRATE").unwrap_or_default();
    let selected = args
        .windows(2)
        .any(|w| w[0] == "--crate-name" && w[1] == wanted);
    let out = std::env::var_os("CA01_REPORT").filter(|_| selected).map(Into::into);
    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::run_compiler(&args, &mut Inventory { out });
    })
}
