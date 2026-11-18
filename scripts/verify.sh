#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
verus_bin="${VERUS_BIN:-$PWD/.tools/verus-x86-linux/verus}"
# Keep feature selection identical for the dependency and its caller.
# Verify the std/alloc configuration by default. Borrowed-only verification
# currently hits Verus's cfg-dependent enum-helper expansion limitation.
feature_args=(--cfg 'feature="std"' --cfg 'feature="alloc"')
while (($#)); do
    case "$1" in
        --features)
            case "${2:-}" in
                alloc) feature_args=(--cfg 'feature="alloc"') ;;
                std) feature_args=(--cfg 'feature="std"' --cfg 'feature="alloc"') ;;
                *) echo 'Supported features: alloc or std' >&2; exit 2 ;;
            esac
            shift 2 ;;
        -h|--help)
            echo 'Usage: scripts/verify.sh [--features alloc|std] (default: std)'
            exit 0 ;;
        *) echo "Unknown argument: $1 (see --help)" >&2; exit 2 ;;
    esac
done

# A fresh artifact directory ensures the imported metadata comes from this run.
artifact_dir="$(mktemp -d "${TMPDIR:-/tmp}/packet-buffer-verus.XXXXXX")"
trap 'rm -rf "$artifact_dir"' EXIT

echo 'Verifying managed'
"$verus_bin" -A warnings --crate-name managed --crate-type lib --edition=2015 \
    third_party/managed/src/lib.rs "${feature_args[@]}" \
    --compile --export "$artifact_dir/managed.vir" \
    -o "$artifact_dir/libmanaged.rlib"

echo 'Verifying packet-buffer against managed from this run'
"$verus_bin" -A warnings --crate-name smoltcp_packet_buffer_verification \
    --crate-type lib --edition=2024 src/lib.rs "${feature_args[@]}" \
    --extern "managed=$artifact_dir/libmanaged.rlib" \
    --import "managed=$artifact_dir/managed.vir" \
    -L "dependency=$artifact_dir"
