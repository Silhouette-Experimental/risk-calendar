import CalendarHeap
import CalendarTree
import CalendarInput
import CalendarSweep
import Calendar

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let external := #[`core.fmt.Formatter.debug_c_like_enum_write_str]
  let ours (m : Name) :=
    [`RiskCalendar, `CalendarHeap, `CalendarTree, `CalendarInput, `CalendarSweep, `Calendar].any
      (·.isPrefixOf m)
  for imp in env.header.imports do
    unless imp.module == `Init || ours imp.module do
      throwError m!"axiom scan does not cover imported module {imp.module}"
  let mut bad : Array MessageData := #[]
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
