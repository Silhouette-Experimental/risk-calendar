import Lake
open Lake DSL

require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"
require riskproof from git "https://github.com/Silhouette-Experimental/risk-kernel.git" @ "d4a7f97b3a758f8fa4e83b8a004c40f9db6d0141" / "proof"

package riskcalendarproof

lean_lib RiskCalendar where
  srcDir := "../model/lean"
  globs := #[.andSubmodules `RiskCalendar]

lean_lib Support
lean_lib CalendarHeap
lean_lib CalendarTree
lean_lib CalendarInput
lean_lib CalendarSweep
lean_lib Calendar
lean_lib Report
lean_lib Compatibility
lean_lib Handoff
lean_lib Install
lean_lib Lifecycle
lean_lib EndToEnd

@[default_target]
lean_lib Axioms
