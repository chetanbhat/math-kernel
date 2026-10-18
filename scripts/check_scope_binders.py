#!/usr/bin/env python3
"""Check that all three variable traversals agree on binder-bearing fields."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
BINDERS = {"Lam", "Pi", "Let", "Sigma"}


def term_arities(rust_source, cs_source, lean_source):
    rust_enum = rust_source.split("pub enum Term {", 1)[1].split("\n}", 1)[0]
    rust = {}
    for line in rust_enum.splitlines():
        match = re.search(r"^\s*([A-Z][A-Za-z0-9]*)(?:\((.*)\))?,?$", line)
        if match:
            rust[match.group(1)] = (match.group(2) or "").count("Box<Term>")

    cs_enum = (ROOT / "csharp/Term.cs").read_text().split("public abstract record Term", 1)[1].split("\n}", 1)[0]
    cs = {}
    for line in cs_enum.splitlines():
        match = re.search(r"public sealed record ([A-Z][A-Za-z0-9]*)(?:\((.*)\))? : Term", line)
        if match:
            cs[match.group(1)] = len(re.findall(r"\bTerm\s+[A-Za-z_]", match.group(2) or ""))

    lean_enum = lean_source.split("inductive Term where", 1)[1].split("deriving", 1)[0]
    lean = {}
    for line in lean_enum.splitlines():
        match = re.search(r"^\s*\|\s+([a-z][A-Za-z0-9]*)\s*:\s*(.*)$", line)
        if match:
            lean[match.group(1)] = sum(bool(re.search(r"\bTerm\b", part)) for part in match.group(2).split("→")[:-1])
    return rust, cs, lean


def port_term_arities(port_source):
    block = port_source.split("inductive RustTerm where", 1)[1].split("deriving", 1)[0]
    port = {}
    for line in block.splitlines():
        match = re.search(r"^\s*\|\s*([a-z][A-Za-z0-9]*)\s*:\s*(.*)$", line)
        if match:
            port[match.group(1)] = sum(
                part.strip() == "RustTerm" for part in match.group(2).split("→")[:-1]
            )
    return port


def traversal_signature(arm, language):
    if language == "Rust":
        match = re.search(r"Term::[A-Z][A-Za-z0-9]*\((.*?)\)\s*=>", arm, re.S)
        if not match:
            return None
        fields = [part.strip() for part in match.group(1).split(",")]
        calls = re.findall(r"\b(child|body)\((\w+)\)\??", arm)
        entries = [(kind == "body", fields.index(field)) for kind, field in calls]
    elif language == "C#":
        match = re.search(r"Term\.[A-Z][A-Za-z0-9]*\((.*?)\)\s*=>", arm, re.S)
        if not match:
            return None
        fields = [re.findall(r"\w+", part)[-1] for part in match.group(1).split(",")]
        calls = re.findall(r"\b(Child|Body)\((\w+)\)", arm)
        entries = [(kind == "Body", fields.index(field)) for kind, field in calls]
    else:
        match = re.search(r"^\s*\|\s+\.[a-z][A-Za-z0-9]*\s+(.*?)\s*=>", arm, re.S)
        if not match:
            return None
        fields = match.group(1).split()
        if language == "Depth model":
            calls = re.findall(
                r"depthCheckedMapVars\s+\(?((?:remaining)(?: - 1)?)\)?\s+"
                r"\(?((?:depth)(?: \+ 1)?)\)?\s+var\s+(\w+)", arm
            )
            entries = [(depth != "depth", fields.index(field)) for _, depth, field in calls]
        elif language == "Index check":
            calls = re.findall(
                r"shiftIndicesCheck\s+maxIndex\s+amount\s+"
                r"\(?((?:depth)(?: \+ 1)?)\)?\s+(\w+)", arm
            )
            entries = [(depth != "depth", fields.index(field)) for depth, field in calls]
        else:
            calls = re.findall(r"mapVars\s+(\w+)\s+var\s+(\(depth \+ 1\)|depth)", arm)
            entries = [(depth != "depth", fields.index(field)) for field, depth in calls]
    return entries


def arms(source, pattern):
    found = {}
    matches = list(re.finditer(pattern, source, re.M))
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(source)
        found[match.group(1)] = source[match.start():end]
    return found


def operation_arms(source, language):
    if language == "Rust":
        pattern = r"^\s*Term::([A-Z][A-Za-z0-9]*)\([^)]*\)\s*=>"
    elif language == "C#":
        pattern = r"^\s*Term\.([A-Z][A-Za-z0-9]*)\([^)]*\)\s*=>"
    else:
        pattern = r"^\s*\|\s+\.([a-z][A-Za-z0-9]*)\s+.*?=>"
    matches = list(re.finditer(pattern, source, re.M | re.S))
    return {
        match.group(1): source[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(source)]
        for i, match in enumerate(matches)
    }


def main():
    rust_source = (ROOT / "src/kernel.rs").read_text()
    cs_source = (ROOT / "csharp/Kernel.cs").read_text()
    lean_source = (ROOT / "metatheory/MiniKernel/Scope.lean").read_text()
    port_source = (ROOT / "metatheory/MiniKernel/PortCorrespondence.lean").read_text()
    rust = rust_source.split("fn map_vars(", 1)[1].split("\n}\n", 1)[0]
    cs = cs_source.split("private static Term MapVars(", 1)[1].split("\n    }", 1)[0]
    lean = lean_source

    rust_arms = operation_arms(rust, "Rust")
    cs_arms = operation_arms(cs, "C#")
    pattern = r"^\s*\| \.([a-z][A-Za-z0-9]*)\b"
    lift_def = lean.split("def liftBy ", 1)[1].split("/- Substitute", 1)[0]
    subst_def = lean.split("def substAt ", 1)[1].split("def substTop", 1)[0]
    lean_lift_arms = arms(lift_def, pattern)
    lean_subst_arms = arms(subst_def, pattern)
    rust_arity, cs_arity, lean_arity = term_arities(rust_source, cs_source, lean_source)
    port_arity = port_term_arities(port_source)
    port_map = port_source.split("def mapVars ", 1)[1].split("/-- Mathematical positive lifting", 1)[0]
    port_arms = operation_arms(port_map, "Lean")
    port_op_arms = port_arms
    depth_map = port_source.split("def depthCheckedMapVars ", 1)[1].split(
        "theorem depthCheckedMapVars_sound", 1
    )[0]
    depth_arms = operation_arms(depth_map, "Depth model")
    index_check = port_source.split("def shiftIndicesCheck ", 1)[1].split(
        "theorem shiftIndicesCheck_iff_indexSafe", 1
    )[0]
    index_arms = operation_arms(index_check, "Index check")

    failures = []
    for name in sorted(BINDERS):
        for label, mapping, token in (
            ("Rust", rust_arms, "body("),
            ("C#", cs_arms, "Body("),
        ):
            arm = mapping.get(name)
            if arm is None or arm.count(token) != 1:
                failures.append(f"{label} {name}: expected exactly one binder-body traversal")
        port_arm = port_arms.get(name.lower() if name != "Let" else "letE", "")
        if port_arm.count("depth + 1") != 1:
            failures.append(f"Port model {name}: expected exactly one incremented binder-body traversal")
        lean_name = {"Lam": "lam", "Pi": "pi", "Let": "letE", "Sigma": "sigma"}[name]
        lift_arm = lean_lift_arms.get(lean_name)
        if lift_arm is None or lift_arm.count("cutoff + 1") != 1:
            failures.append(f"Lean liftBy {lean_name}: expected exactly one incremented binder cutoff")
        subst_arm = lean_subst_arms.get(lean_name)
        if subst_arm is None or subst_arm.count("depth + 1") != 1:
            failures.append(f"Lean substAt {lean_name}: expected exactly one incremented binder depth")

    for name in (set(rust_arms) & set(cs_arms)) - BINDERS:
        if rust_arms[name].count("body(") or cs_arms[name].count("Body("):
            failures.append(f"unexpected binder-body traversal in non-binder constructor {name}")
        lean_name = {"Bound": "var", "Let": "letE"}.get(
            name, name[0].lower() + name[1:]
        )
        for label, mapping, token in (
            ("liftBy", lean_lift_arms, "cutoff + 1"),
            ("substAt", lean_subst_arms, "depth + 1"),
        ):
            arm = mapping.get(lean_name, "")
            if token in arm:
                failures.append(f"unexpected binder-depth increment in Lean {label} {lean_name}")
        port_name = name[0].lower() + name[1:]
        if name == "Let":
            port_name = "letE"
        if "depth + 1" in port_arms.get(port_name, ""):
            failures.append(f"unexpected binder-depth increment in port model {name}")

    for name, arity in rust_arity.items():
        if cs_arity.get(name) != arity:
            failures.append(f"Rust/C# {name}: term-field arities differ")
        lean_name = {"Bound": "var", "Let": "letE"}.get(name, name[0].lower() + name[1:])
        if lean_arity.get(lean_name) != arity:
            failures.append(f"Rust/Lean {name}: term-field arities differ")
        port_name = {"Bound": "bound", "Let": "letE"}.get(
            name, name[0].lower() + name[1:]
        )
        if port_arity.get(port_name) != arity:
            failures.append(f"Rust/port model {name}: term-field arities differ")
        rust_count = rust_arms.get(name, "").count("child(") + rust_arms.get(name, "").count("body(")
        cs_count = cs_arms.get(name, "").count("Child(") + cs_arms.get(name, "").count("Body(")
        lift_count = lean_lift_arms.get(lean_name, "").count("liftBy amount ")
        subst_count = lean_subst_arms.get(lean_name, "").count("substAt replacement ")
        for label, actual in (("Rust", rust_count), ("C#", cs_count), ("Lean liftBy", lift_count), ("Lean substAt", subst_count)):
            if actual != arity:
                failures.append(f"{label} {name}: expected {arity} recursively traversed term fields, found {actual}")
        port_count = port_arms.get(port_name, "").count("mapVars ")
        if port_count != arity:
            failures.append(f"Port model {name}: expected {arity} recursively traversed term fields, found {port_count}")
        depth_count = depth_arms.get(port_name, "").count("depthCheckedMapVars ")
        if depth_count != arity:
            failures.append(
                f"Depth model {name}: expected {arity} recursively traversed term fields, found {depth_count}"
            )
        index_count = index_arms.get(port_name, "").count("shiftIndicesCheck ")
        if index_count != arity:
            failures.append(
                f"Index check {name}: expected {arity} recursively traversed term fields, found {index_count}"
            )
        if arity:
            signatures = (
                ("Rust", rust_arms, r"^\s*Term::([A-Z][A-Za-z0-9]*)\("),
                ("C#", cs_arms, r"^\s*Term\.([A-Z][A-Za-z0-9]*)\("),
                ("Port model", port_op_arms, pattern),
                ("Depth model", depth_arms, pattern),
                ("Index check", index_arms, pattern),
            )
            actual_signatures = []
            for label, mapping, _ in signatures:
                lookup_name = name if label not in ("Port model", "Depth model", "Index check") else port_name
                signature = traversal_signature(mapping.get(lookup_name, ""), label)
                if signature is None:
                    failures.append(f"{label} {name}: unable to inspect recursive field traversal")
                else:
                    actual_signatures.append((label, signature))
            if actual_signatures and len({tuple(sig) for _, sig in actual_signatures}) != 1:
                failures.append(f"{name}: ordered recursive-field/binder-depth traversal differs: {actual_signatures}")

    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print("Term field traversal order and binder behavior match across Rust, C#, and Lean.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
