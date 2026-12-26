// Stands in for every dependency build script. Reads two variables, prints cfg lines,
// and writes the one file that a dependency includes on x86-64 hosts.
fn main() {
    println!("cargo:rerun-if-changed=Cargo.toml");
    match std::env::var("CARGO_PKG_NAME").as_deref() {
        Ok("proc-macro2") => println!("cargo:rustc-cfg=wrap_proc_macro"),
        Ok("cpufeatures") => {
            // The last two rules of the real script. It puts a rule before them for each
            // feature name that rustc does not know, only to avoid a lint.
            let out = std::env::var_os("OUT_DIR").expect("OUT_DIR");
            std::fs::write(std::path::Path::new(&out).join("feature_cfg.rs"), FEATURE_CFG).expect("feature_cfg.rs");
        }
        _ => {}
    }
}

const FEATURE_CFG: &str = r#"#[macro_export]
#[doc(hidden)]
macro_rules! __feature_cfg {
    ($all:tt [$feature:tt, $($rest:tt)*] => $body:expr) => {
        $crate::__feature_cfg!($all [$($rest)*] => $body)
    };
    ($all:tt [] => $body:expr) => {
        $crate::__unless_target_features!(@check $all => $body)
    };
}
"#;
