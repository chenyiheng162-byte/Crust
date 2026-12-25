// Stands in for every dependency build script. Reads one variable, prints cfg lines.
fn main() {
    println!("cargo:rerun-if-changed=Cargo.toml");
    if std::env::var("CARGO_PKG_NAME").as_deref() == Ok("proc-macro2") {
        println!("cargo:rustc-cfg=wrap_proc_macro");
    }
}
