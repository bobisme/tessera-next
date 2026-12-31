//! The build ID is a digest of the whole program, made by the linker. What src/kept.rs keeps counts only for the same one.
fn main() {
    println!("cargo::rustc-link-arg-bins=-Wl,--build-id=sha1");
    println!("cargo::rerun-if-changed=build.rs");
}
