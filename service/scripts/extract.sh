#!/usr/bin/env bash
set -euo pipefail
: "${AENEAS_DIR:?set AENEAS_DIR to an unpacked Aeneas release}"
cd "$(dirname "$0")/../.."
out=target/aeneas-service
mkdir -p "$out"
"$AENEAS_DIR/charon" cargo --preset=aeneas --dest-file "$out/risk_calendar_service.llbc" -- -p risk-calendar-service
"$AENEAS_DIR/aeneas" -backend lean -split-files -dest "$out" "$out/risk_calendar_service.llbc"
cp "$out/Types.lean" "$out/Funs.lean" service/proof/ServiceRisk/
