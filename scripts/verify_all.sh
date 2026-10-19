#!/usr/bin/env bash
set -euo pipefail

root_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

cargo_bin="${CARGO_BIN:-cargo}"
if [[ -n "${DOTNET_BIN:-}" ]]; then
  dotnet_bin="$DOTNET_BIN"
elif command -v dotnet >/dev/null 2>&1; then
  dotnet_bin="dotnet"
elif [[ -x "${HOME}/.dotnet/dotnet" ]]; then
  dotnet_bin="${HOME}/.dotnet/dotnet"
else
  printf '%s\n' 'dotnet not found. Put dotnet on PATH, set DOTNET_BIN, or install it under ~/.dotnet.' >&2
  exit 127
fi

"$cargo_bin" test --manifest-path "$root_dir/Cargo.toml"
"$dotnet_bin" run --project "$root_dir/csharp/MiniKernel.csproj" -- selftest
"$cargo_bin" build --release --manifest-path "$root_dir/Cargo.toml"
"$dotnet_bin" build "$root_dir/csharp/MiniKernel.csproj" -c Release
python3 "$root_dir/scripts/check_ports.py" --cases 64
"$root_dir/scripts/verify_metatheory.sh"
