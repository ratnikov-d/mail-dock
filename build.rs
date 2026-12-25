use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=assets/maildock.ico");
    println!("cargo:rerun-if-env-changed=WINDRES");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows") {
        return;
    }
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    let icon = manifest.join("assets").join("maildock.ico");
    if !icon.is_file() {
        println!("cargo:warning=assets/maildock.ico not found; icon will not be embedded");
        return;
    }
    let rc = out.join("maildock.rc");
    let obj = out.join("maildock_icon.o");
    let line = format!("1 ICON \"{}\"\n", icon.to_string_lossy().replace('\\', "/"));
    if std::fs::write(&rc, line).is_err() {
        return;
    }
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(w) = std::env::var("WINDRES") {
        if !w.is_empty() {
            candidates.push(PathBuf::from(w));
        }
    }
    candidates.push(PathBuf::from("windres"));
    for p in [
        "C:/msys64/mingw64/bin/windres.exe",
        "C:/msys64/ucrt64/bin/windres.exe",
        "C:/msys64/clang64/bin/windres.exe",
    ] {
        candidates.push(PathBuf::from(p));
    }
    for windres in candidates {
        let status = Command::new(&windres)
            .arg("--input")
            .arg(&rc)
            .arg("--output")
            .arg(&obj)
            .arg("--output-format=coff")
            .status();
        if let Ok(s) = status {
            if s.success() {
                println!("cargo:rustc-link-arg={}", obj.display());
                return;
            }
        }
    }
    println!("cargo:warning=windres not found; application icon will not be embedded");
}
