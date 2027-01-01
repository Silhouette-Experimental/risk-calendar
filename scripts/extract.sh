#!/usr/bin/env bash
set -euo pipefail
: "${AENEAS_DIR:?set AENEAS_DIR to an unpacked Aeneas release}"
cd "$(dirname "$0")/.."

scripts/check-pins.sh

# Always resolve: Lake then checks out the pinned kernel if the local copy is older.
(cd proof && lake exe cache get)

stage=target/aeneas/stage
out=target/aeneas/out
rm -rf "$stage" "$out"
mkdir -p "$stage/src/risk_calendar" "$out"

cp proof/.lake/packages/riskproof/Cargo.toml "$stage/Cargo.toml"
cat >> "$stage/Cargo.toml" <<'EOF'

[features]
default = ["handoff"]
handoff = []
EOF

cp -R proof/.lake/packages/riskproof/src/. "$stage/src/"
cat >> "$stage/src/lib.rs" <<'EOF'

extern crate self as risk_kernel;
pub mod risk_calendar;
EOF

cp -R src/. "$stage/src/risk_calendar/"
mv "$stage/src/risk_calendar/lib.rs" "$stage/src/risk_calendar/mod.rs"

(
  cd "$stage"
  "$AENEAS_DIR/charon" cargo --preset=aeneas --dest-file ../risk_kernel.llbc
)

"$AENEAS_DIR/aeneas" -backend lean -split-files -abort-on-error -dest "$out" target/aeneas/risk_kernel.llbc

grep -E -q "^def risk_calendar\.publish($| )" "$out/Funs.lean"
grep -E -q "^def risk_calendar\.handoff\.Maker\.handoff($| )" "$out/Funs.lean"

cp "$out/Types.lean" "$out/Funs.lean" proof/.lake/packages/riskproof/proof/RiskKernel/
