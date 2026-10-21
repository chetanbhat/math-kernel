//! Command-line front end: read one `.mk` file, print one `ok` line per
//! declaration, and exit non-zero on the first failure (error on stderr).
//!
//! Exit codes: 0 = every declaration checked; 1 = a declaration failed to
//! elaborate or check; 2 = usage error or unreadable file. Keeping CLI
//! failures (2) distinct from proof failures (1) lets scripts tell "you
//! invoked me wrong" apart from "your proof is wrong".
mod kernel;
mod syntax;
mod ts_syntax;

use std::env;
use std::fs;
use std::process::ExitCode;

use syntax::elaborate_source;

/// Stack size for the checker thread. Elaboration and checking recurse over
/// term depth (binders, `succ` chains, pretty-printing), so deep-but-legal
/// inputs need far more than the default 8 MiB main-thread stack; running
/// them on this thread turns would-be aborts (SIGABRT, outside the 0/1/2
/// contract) into clean rejections. This is a front-end change only: the
/// kernel's rules are untouched. Inputs deeper than `MAX_BINDER_DEPTH` /
/// `MAX_SYNTAX_DEPTH` are still rejected by the elaborator's caps.
const CHECKER_STACK: usize = 256 * 1024 * 1024;

fn usage() -> String {
    "usage: mini-kernel <file.mk> | mini-kernel --to-ts <file.mk>".to_string()
}

/// Print the canonical TypeScript-syntax rendering of a source file:
/// one declaration per line, comments not preserved. Parse-level only, so
/// files that fail checking still convert.
fn run_to_ts(path: &str) -> ExitCode {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let decls = ts_syntax::parse_file(&src);
    match decls {
        Ok(decls) => {
            println!("{}", ts_syntax::render_file(&decls));
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}

fn run_file(path: &str) -> ExitCode {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    match elaborate_source(&src) {
        Ok((_env, log)) => {
            for line in log {
                println!("{line}");
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() == 3 && args[1] == "--to-ts" {
        let path = args[2].clone();
        let child = std::thread::Builder::new()
            .name("mini-kernel-convert".to_string())
            .stack_size(CHECKER_STACK)
            .spawn(move || run_to_ts(&path));
        return match child {
            Ok(handle) => match handle.join() {
                Ok(code) => code,
                Err(_) => {
                    eprintln!("error: converter thread failed");
                    ExitCode::from(1)
                }
            },
            Err(e) => {
                eprintln!("error: cannot start converter thread: {e}");
                ExitCode::from(2)
            }
        };
    }
    if args.len() != 2 {
        eprintln!("{}", usage());
        return ExitCode::from(2);
    }
    let path = args[1].clone();
    let child = std::thread::Builder::new()
        .name("mini-kernel-check".to_string())
        .stack_size(CHECKER_STACK)
        .spawn(move || run_file(&path));
    match child {
        Ok(handle) => match handle.join() {
            Ok(code) => code,
            Err(_) => {
                eprintln!("error: checker thread failed");
                ExitCode::from(1)
            }
        },
        Err(e) => {
            eprintln!("error: cannot start checker thread: {e}");
            ExitCode::from(2)
        }
    }
}
