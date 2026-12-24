//! One JSON request on standard input, one JSON result (`docs/interfaces.md`).
use std::io::{self, Read, Write};

fn answer() -> Result<(), String> {
    let mut request = Vec::new();
    io::stdin()
        .read_to_end(&mut request)
        .map_err(|e| e.to_string())?;
    let threads = std::thread::available_parallelism().map_err(|e| e.to_string())?;
    let output = forecast::run(&request, threads.get())?;
    let mut out = io::stdout().lock();
    serde_json::to_writer(&mut out, &output).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

fn main() {
    if let Err(e) = answer() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
