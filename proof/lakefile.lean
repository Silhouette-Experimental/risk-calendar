import Lake
open Lake DSL

require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"
require riskproof from git "https://github.com/Silhouette-Experimental/risk-kernel.git" @ "86c36ee39fa428a9c953f93ff6cfc0efa7b83480" / "proof"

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
