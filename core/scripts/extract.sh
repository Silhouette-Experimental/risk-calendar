#!/usr/bin/env bash
set -euo pipefail
: "${AENEAS_DIR:?set AENEAS_DIR to an unpacked Aeneas release}"
cd "$(dirname "$0")/../.."
out=target/aeneas-calendar
mkdir -p "$out"
"$AENEAS_DIR/charon" cargo --preset=aeneas --dest-file "$out/risk_calendar_core.llbc" -- -p risk-calendar-core
"$AENEAS_DIR/aeneas" -backend lean -split-files -dest "$out" "$out/risk_calendar_core.llbc"
cp "$out/Types.lean" "$out/Funs.lean" core/proof/CalendarRisk/
