//! Verus Extractor: transforms Hydro source code into plain Rust suitable for Verus verification.
//!
//! This tool:
//! 1. Parses a Hydro Rust source file
//! 2. Expands `sliced!` macro invocations into explicit tick body functions
//! 3. Extracts `q!(...)` closure bodies into plain Rust closures
//! 4. Outputs clean Rust that Verus can reason about
//!
//! Usage: verus_extractor <input.rs> [output.rs]

use std::env;
use std::fs;

use quote::ToTokens;

mod extract;
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: verus_extractor <input.rs> [output.rs]");
        std::process::exit(1);
    }

    let input_path = &args[1];
    let source = fs::read_to_string(input_path).unwrap_or_else(|e| {
        eprintln!("Error reading {}: {}", input_path, e);
        std::process::exit(1);
    });

    let syntax_tree = syn::parse_file(&source).unwrap_or_else(|e| {
        eprintln!("Error parsing {}: {}", input_path, e);
        std::process::exit(1);
    });

    let extracted = extract::extract_file(&syntax_tree);

    let output = extracted.to_string();
    // Run through prettyplease if available, otherwise just output raw
    let formatted = try_format(&output).unwrap_or(output);

    if args.len() >= 3 {
        fs::write(&args[2], &formatted).unwrap_or_else(|e| {
            eprintln!("Error writing {}: {}", args[2], e);
            std::process::exit(1);
        });
    } else {
        println!("{}", formatted);
    }
}

fn try_format(code: &str) -> Option<String> {
    let file = syn::parse_file(code).ok()?;
    Some(prettyplease::unparse(&file))
}
