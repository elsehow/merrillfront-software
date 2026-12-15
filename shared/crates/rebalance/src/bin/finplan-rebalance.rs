use std::io::{self, Read};
fn main() {
    let mut bytes = Vec::new();
    if let Err(e) = io::stdin()
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())
        .and_then(|_| rebalance::run(&bytes))
        .and_then(|result| serde_json::to_writer(io::stdout(), &result).map_err(|e| e.to_string()))
    {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
