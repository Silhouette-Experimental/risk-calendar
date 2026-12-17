#!/usr/bin/env bash
set -euo pipefail
: "${AENEAS_DIR:?set AENEAS_DIR to an unpacked Aeneas release}"
cd "$(dirname "$0")/.."
out=target/aeneas
mkdir -p "$out" proof/CalendarRisk
"$AENEAS_DIR/charon" cargo --preset=aeneas --dest-file "$out/risk_calendar.llbc" -- --features handoff
"$AENEAS_DIR/aeneas" -backend lean -split-files -dest "$out" "$out/risk_calendar.llbc"
cp "$out/Types.lean" "$out/Funs.lean" proof/CalendarRisk/
