#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
verus_bin="${VERUS_BIN:-$PWD/.tools/verus-x86-linux/verus}"
verus_dir="$(cd "$(dirname "$verus_bin")" && pwd)"
exec "$verus_dir/cargo-verus" verify "$@" -- \
    --extern "vstd=$verus_dir/libvstd.rlib" \
    -L "dependency=$verus_dir"
