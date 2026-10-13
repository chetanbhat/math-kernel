#!/usr/bin/env python3
"""On-demand stress probe for the resource-exhaustion hardening.

Demonstrates the millions-scale working limits in both ports with timings:
million-scale `Nat` literals must CHECK SUCCESSFULLY (not merely fail
cleanly), deep-but-legal binder nesting must check, and over-cap inputs must
fail cleanly with byte-identical diagnostics.

This is NOT part of the default gates (it allocates ~256 MiB checker-thread
stacks and takes tens of seconds); run it explicitly:

    python3 scripts/stress_limits.py [--dotnet PATH]

Builds both release binaries first, like scripts/check_ports.py.
"""

import argparse
import resource
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

LITERAL_SIZES = (1_000_000, 2_000_000)
# Just under the binder cap (10_000): must still check successfully.
NESTING_DEPTH = 9_000


def nested_lams(n):
    term, ty = "zero", "Nat"
    for i in range(n - 1, -1, -1):
        term = f"(lam (x{i} : Nat) {term})"
        ty = f"(pi (x{i} : Nat) {ty})"
    return f"(check {term} {ty})\n"


def run(cmd, path):
    """Run one CLI, returning (exit, stdout, stderr, seconds)."""
    start = time.perf_counter()
    proc = subprocess.run(cmd + [str(path)], capture_output=True, timeout=600)
    elapsed = time.perf_counter() - start
    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    return proc.returncode, proc.stdout, proc.stderr, elapsed, peak_mb


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dotnet', default=shutil.which('dotnet') or str(Path.home() / '.dotnet/dotnet'))
    args = parser.parse_args()

    subprocess.run(['cargo', 'build', '--release'], cwd=ROOT, check=True,
                   capture_output=True)
    subprocess.run([args.dotnet, 'build', 'csharp', '-c', 'Release'], cwd=ROOT,
                   check=True, capture_output=True)
    rust = [str(ROOT / 'target/release/mini-kernel')]
    csharp = [args.dotnet, str(ROOT / 'csharp/bin/Release/net8.0/MiniKernel.dll')]
    ports = (('Rust', rust), ('C#', csharp))

    print(f'{"case":<28} {"port":<6} {"exit":<5} {"seconds":<9} {"peakRSS_MB":<11} note')
    with tempfile.TemporaryDirectory(prefix='math-kernel-stress-') as tmp:
        tmp = Path(tmp)

        for size in LITERAL_SIZES:
            path = tmp / f'nat{size}.mk'
            path.write_text(f'(check {size} Nat)\n')
            results = []
            for name, cmd in ports:
                code, out, err, secs, peak = run(cmd, path)
                assert code == 0, (name, size, code, out, err)
                assert out == b'1: ok check\n', (name, size, out)
                results.append((name, code, secs, peak))
                print(f'Nat literal {size:<14} {name:<6} {code:<5} {secs:<9.2f} {peak:<11.0f} must CHECK')
            assert results[0][1] == results[1][1] == 0

        path = tmp / 'nest.mk'
        path.write_text(nested_lams(NESTING_DEPTH))
        print(f'nesting fixture: {path.stat().st_size // 1024} KiB source', flush=True)
        for name, cmd in ports:
            code, out, err, secs, peak = run(cmd, path)
            assert code == 0, (name, code, out, err)
            assert out == b'1: ok check\n', (name, out)
            print(f'{NESTING_DEPTH} nested lams{"":<9} {name:<6} {code:<5} {secs:<9.2f} {peak:<11.0f} must CHECK')

        # Over-cap inputs fail cleanly (exit 1) with byte-identical output.
        cases = {
            'over nat cap': ('(check 10000001 Nat)\n',
                             b'', b'error: declaration 1: nat literal too large\n'),
            'over binder cap': (nested_lams(10_001),
                                b'', b'error: declaration 1: maximum nesting depth exceeded\n'),
            'huge false claim': ('(check (refl Nat 1000000) (Eq Nat 1000000 1000001))\n', None, None),
        }
        for label, (src, want_out, want_err) in cases.items():
            path = tmp / 'cap.mk'
            path.write_text(src)
            outs = []
            for name, cmd in ports:
                code, out, err, secs, peak = run(cmd, path)
                assert code == 1, (label, name, code, out, err)
                if want_out is not None:
                    assert out == want_out, (label, name, out)
                    assert err == want_err, (label, name, err)
                outs.append((out, err))
                print(f'{label:<28} {name:<6} {code:<5} {secs:<9.2f} {peak:<11.0f} clean error')
            assert outs[0] == outs[1], (label, 'ports diverge', outs)
            if want_out is None:
                assert b'type mismatch: inferred (Eq Nat 1000000 1000000)' in outs[0][1], outs

    print('stress_limits: all millions-scale checks passed in both ports.')


if __name__ == '__main__':
    main()
