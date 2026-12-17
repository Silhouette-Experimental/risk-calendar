#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

rev=$(sed -n 's/.*risk-kernel\.git.*rev = "\([0-9a-f]\{40\}\)".*/\1/p' Cargo.toml)
[[ -n "$rev" ]] || { echo "Cargo.toml must pin risk-kernel by 40-char rev"; exit 1; }

grep -q "risk-kernel.git?rev=$rev#$rev" Cargo.lock || { echo "Cargo.lock out of sync with $rev"; exit 1; }
for f in model/lean/lakefile.lean proof/lakefile.lean; do
  grep -q "@ \"$rev\"" "$f" || { echo "$f does not pin $rev"; exit 1; }
done
for f in model/lean/lake-manifest.json proof/lake-manifest.json; do
  grep -q "\"rev\": \"$rev\"" "$f" || { echo "$f does not resolve to $rev"; exit 1; }
done
diff -u model/lean/lean-toolchain proof/lean-toolchain
echo "All risk-kernel pins and Lean toolchains match $rev"
