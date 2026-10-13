#!/usr/bin/env python3
"""Compare both compiled checkers on fixtures and generated computation proofs.

Build first with cargo build --release and dotnet build csharp -c Release.
No third-party Python packages are needed. The generated cases use a small
independent evaluator: its integer result is checked by refl, then deliberately
changed to ensure both engines reject the false equality.
"""
import argparse
from pathlib import Path
import random
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def natural(rng, depth, scope=()):
    if depth == 0:
        if scope and rng.randrange(2):
            return rng.choice(scope)
        n = rng.randrange(4)
        return str(n), n
    a, av = natural(rng, depth - 1, scope)
    b, bv = natural(rng, depth - 1, scope)
    kind = rng.randrange(10)
    if kind == 0:
        return f'(succ {a})', av + 1
    if kind in (1, 2):
        name = f'x{depth}'
        body, value = natural(rng, depth - 1, scope + ((name, av),))
        if kind == 1:
            return f'((lam ({name} : Nat) {body}) {a})', value
        return f'(let ({name} : Nat := {a}) {body})', value
    if kind == 3:
        return f'(fst (pair (Sigma (x : Nat) Nat) {a} {b}))', av
    if kind == 4:
        return f'(snd (pair (Sigma (x : Nat) Nat) {a} {b}))', bv
    if kind == 5:
        side = rng.choice(('inl', 'inr'))
        term = (f'(sumRec (lam (_ : (Sum Nat Nat)) Nat) '
                f'(lam (x : Nat) x) (lam (x : Nat) (succ x)) '
                f'({side} (Sum Nat Nat) {a}))')
        return term, av + (side == 'inr')
    if kind == 6:
        return f'(unitRec (lam (_ : Unit) Nat) {a} star)', av
    if kind == 8:
        return (f'(eqRec Nat zero (lam (y : Nat) (lam (e : (Eq Nat zero y)) Nat)) '
                f'{a} zero (refl Nat zero))'), av
    if kind == 9:
        # Shadowing: the inner let rebinds the lam parameter, so the body
        # resolves `x` to the closed initializer, not the applied argument.
        # The initializer is closed on purpose: an open one would be captured
        # by the lam binder and the oracle value below would be wrong.
        c, cv = natural(rng, depth - 1, ())
        body, value = natural(rng, depth - 1, scope + (('x', cv),))
        return f'((lam (x : Nat) (let (x : Nat := {c}) {body})) {b})', value
    n = rng.randrange(4)
    return (f'(natRec (lam (_ : Nat) Nat) {a} '
            f'(lam (n : Nat) (lam (ih : Nat) (succ ih))) {n})'), av + n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dotnet', default=shutil.which('dotnet') or str(Path.home()/'.dotnet/dotnet'))
    parser.add_argument('--cases', type=int, default=64)
    args = parser.parse_args()
    commands = [[str(ROOT/'target/release/mini-kernel')],
                [args.dotnet, str(ROOT/'csharp/bin/Release/net8.0/MiniKernel.dll')]]
    count = 0

    def compare(path, expected):
        nonlocal count
        results = [subprocess.run(cmd + [str(path)], capture_output=True, timeout=60)
                   for cmd in commands]
        observations = [(r.returncode, r.stdout, r.stderr) for r in results]
        if any(r.returncode != expected for r in results) or observations[0] != observations[1]:
            raise AssertionError(f'{path.name}: expected exit {expected}; Rust/C#: {observations!r}')
        count += 1

    for path in sorted((ROOT/'examples').glob('*.mk')):
        compare(path, 0)
    compare(ROOT/'tests/soundness/accept.mk', 0)
    for path in sorted((ROOT/'tests/soundness/reject').glob('*.mk')):
        compare(path, 1)
    print(f'Fixtures and examples: {count} identical results.', flush=True)
    rng = random.Random(20261013)
    with tempfile.TemporaryDirectory(prefix='math-kernel-ports-') as tmp:
        path = Path(tmp)/'generated.mk'
        for _ in range(args.cases):
            term, value = natural(rng, 3)
            for offset in (0, 1):
                path.write_text(f'(check (refl Nat {term}) (Eq Nat {term} {value + offset}))\n')
                compare(path, offset)
    print(f'All {count} cases matched exit status, stdout, and stderr.')


if __name__ == '__main__':
    main()
