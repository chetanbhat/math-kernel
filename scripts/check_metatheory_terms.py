#!/usr/bin/env python3
"""Fail if the independent Lean term model drifts from either kernel AST."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def rust_terms():
    source = (ROOT / "src/kernel.rs").read_text()
    block = source.split("pub enum Term {", 1)[1].split("\n}", 1)[0]
    return set(re.findall(r"^\s{4}([A-Z][A-Za-z0-9]*)\s*(?:\(|,)", block, re.M))


def csharp_terms():
    source = (ROOT / "csharp/Term.cs").read_text()
    return set(re.findall(r"public sealed record ([A-Z][A-Za-z0-9]*)\b", source))


def lean_terms():
    source = (ROOT / "metatheory/MiniKernel/Scope.lean").read_text()
    block = source.split("inductive Term where", 1)[1].split("deriving", 1)[0]
    return set(re.findall(r"^\s*\|\s+([a-z][A-Za-z0-9]*)\s*:", block, re.M))


def port_terms():
    source = (ROOT / "metatheory/MiniKernel/PortCorrespondence.lean").read_text()
    block = source.split("inductive RustTerm where", 1)[1].split("deriving", 1)[0]
    return set(re.findall(r"^\s*\|\s+([a-z][A-Za-z0-9]*)\s*:", block, re.M))


def lean_name(rust_name):
    return {"Bound": "var", "Let": "letE"}.get(
        rust_name, rust_name[0].lower() + rust_name[1:]
    )


def main():
    rust = rust_terms()
    csharp = csharp_terms()
    lean = lean_terms()
    port = port_terms()
    expected = {lean_name(name) for name in rust}
    failures = []
    if rust != csharp:
        failures.append(
            f"Rust/C# differ: Rust-only={sorted(rust - csharp)}, C#-only={sorted(csharp - rust)}"
        )
    if expected != lean:
        failures.append(
            f"Kernel/Lean differ: kernel-only={sorted(expected - lean)}, Lean-only={sorted(lean - expected)}"
        )
    expected_port = {"Bound": "bound", "Let": "letE"}.get
    expected_port_names = {expected_port(name, name[0].lower() + name[1:]) for name in rust}
    if expected_port_names != port:
        failures.append(
            f"Kernel/port model differ: kernel-only={sorted(expected_port_names - port)}, "
            f"port-only={sorted(port - expected_port_names)}"
        )
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"Term ASTs match: {len(rust)} constructors in Rust, C#, and Lean.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
