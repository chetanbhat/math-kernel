//! Command-line front end: read one `.mk` file, print one `ok` line per
//! declaration, and exit non-zero on the first failure (error on stderr).
//!
//! Exit codes: 0 = every declaration checked; 1 = a declaration failed to
//! elaborate or check; 2 = usage error or unreadable file. Keeping CLI
//! failures (2) distinct from proof failures (1) lets scripts tell "you
//! invoked me wrong" apart from "your proof is wrong".
mod kernel;
mod syntax;

use std::env;
use std::fs;
use std::process::ExitCode;

use syntax::elaborate_source;

fn usage() -> String {
    "usage: mini-kernel <file.mk>".to_string()
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("{}", usage());
        return ExitCode::from(2);
    }
    let src = match fs::read_to_string(&args[1]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cannot read {}: {e}", args[1]);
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
