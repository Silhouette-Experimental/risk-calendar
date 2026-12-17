import Lake
open Lake DSL

require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"
require riskproof from git "https://github.com/Silhouette-Experimental/risk-kernel.git" @ "andreas/verified-book" / "proof"

package riskcalendarproof

lean_lib RiskCalendar where
  srcDir := "../model/lean"
  globs := #[.andSubmodules `RiskCalendar]

@[default_target]
lean_lib CalendarHeap

@[default_target]
lean_lib CalendarTree

@[default_target]
lean_lib CalendarInput

@[default_target]
lean_lib CalendarSweep

@[default_target]
lean_lib Calendar

@[default_target]
lean_lib Report

@[default_target]
lean_lib Compatibility

@[default_target]
lean_lib Handoff

@[default_target]
lean_lib Install

@[default_target]
lean_lib Lifecycle

@[default_target]
lean_lib EndToEnd

@[default_target]
lean_lib Axioms
