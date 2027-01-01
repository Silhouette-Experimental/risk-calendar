import CalendarHeap
import CalendarTree
import CalendarInput
import CalendarSweep
import Calendar
import Report
import Compatibility
import Handoff
import Install
import Lifecycle
import EndToEnd

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let external := #[`core.fmt.Formatter.debug_c_like_enum_write_str]
  let ours (m : Name) :=
    [`Risk, `RiskKernel, `Bridge, `Admission, `Schedule, `Book, `RiskCalendar, `Support,
     `CalendarHeap, `CalendarTree, `CalendarInput, `CalendarSweep, `Calendar,
     `Report, `Compatibility, `Handoff, `Install, `Lifecycle, `EndToEnd].any
      (·.isPrefixOf m)
  let anchors := #[
    ``RiskCalendar.Events.Input.aggregate_eq,
    ``RiskCalendar.Events.Input.publish_correct,
    ``RiskCalendar.Events.Input.publish_irredundant,
    ``RiskCalendar.Events.Input.aggregate_mono,
    ``RiskCalendar.Events.Input.published_admitted_solo,
    ``Calendar.publish_success,
    ``Calendar.publish_refines,
    ``Calendar.publish_error,
    ``Calendar.publish_schedule_spec,
    ``Compatibility.compatibility_spec,
    ``InstallProof.install_spec,
    ``HandoffProof.handoff_spec,
    ``Lifecycle.trace_projects,
    ``EndToEnd.publish_install_handoff,
    ``EndToEnd.normal_trace_bounds
  ]
  for imp in env.header.imports do
    unless imp.module == `Init || ours imp.module do
      throwError m!"axiom scan does not cover imported module {imp.module}"
  let mut bad : Array MessageData := #[]
  for a in anchors do
    for ax in ← collectAxioms a do
      unless allowed.contains ax do bad := bad.push m!"anchor {a} depends on {ax}"
  let mut theorems : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless ours m do continue
    for n in d.constNames do
      match env.find? n with
      | some (.thmInfo _) =>
        theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do bad := bad.push m!"{n} depends on {ax}"
      | some (.axiomInfo _) =>
        unless external.contains n do bad := bad.push m!"{n} is an axiom"
      | _ => pure ()
  let list := MessageData.joinSep bad.toList ", "
  unless bad.isEmpty do
    throwError m!"axioms beyond propext, Classical.choice and Quot.sound: {list}"
  logInfo m!"{theorems} theorems use only propext, Classical.choice and Quot.sound"
