import Lean
open Lean

/- Cross-check ModuleData.constants before the environment merges names.
   For repeated theorem names, compare types and bodies. Check each proof under
   a fresh name in the same imported environment. No changes to the import files. -/
def inspectCopies (env : Environment) (input dest : String) : IO Unit := do
  let project : Std.HashSet String := .ofArray (← IO.FS.lines input)
  let mods := env.header.moduleNames
  let out ← IO.FS.Handle.mk dest .write
  out.putStrLn "module\tname\tselectedModule\tkind\tsameType\tsameBody\tself\ttypeSorry\tvalueSorry\tdeps"
  let mut namesSeen : Std.HashSet Name := {}
  let mut repeats : Std.HashSet Name := {}
  let mut total := 0
  for m in mods, d in env.header.moduleData do
    if project.contains m.toString then
      unless d.constNames == d.constants.map (·.name) do
        throw (.userError s!"Name array mismatch in {m}")
      for n in d.constNames do
        total := total+1
        if namesSeen.contains n then repeats := repeats.insert n
        namesSeen := namesSeen.insert n
  IO.println s!"total {total} unique {namesSeen.size} repeated names {repeats.size}"
  let ker := env.toKernelEnv
  let mut nChecked := 0
  let mut nDiff := 0
  let mut nSorry := 0
  for m in mods, d in env.header.moduleData do
    if !project.contains m.toString then continue
    for c in d.constants do
      let val ← pure (c.value? (allowOpaque := true))
      let tS := c.type.hasSorry
      let vS := val.any (·.hasSorry)
      if tS || vS then
        IO.println s!"sorry {m} {c.name} type {tS} value {vS} synthetic {c.type.hasSyntheticSorry} {val.any (·.hasSyntheticSorry)}"
        nSorry := nSorry+1
      let some winner := ker.find? c.name | throw (.userError s!"Absent merged name {c.name}")
      let some wi := env.getModuleIdxFor? c.name | throw (.userError s!"Missing module {c.name}")
      let wm := mods[wi.toNat]!
      let eqt := winner.type == c.type && winner.levelParams == c.levelParams
      let eqv := (winner.value? (allowOpaque := true)) == val
      unless eqt do throw (.userError s!"Type not equal {c.name}")
      if !(repeats.contains c.name) then
        unless eqv && wm == m do throw (.userError s!"Mismatch of unique occurrence {m} {c.name}")
        continue
      let .thmInfo info := c | throw (.userError s!"Non-theorem duplicate {c.name}")
      let .thmInfo win := winner | throw (.userError s!"Non-theorem winner {c.name}")
      unless info.all == win.all do throw (.userError s!"Different blocks {c.name}")
      let deps := c.getUsedConstantsAsSet.toList
      let selfRef := deps.contains c.name
      let ds := String.intercalate "\t" (deps.map fun n => ((n.toString.replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r")
      out.putStrLn s!"{m}\t{c.name}\t{wm}\tthm\t{eqt}\t{eqv}\t{selfRef}\t{tS}\t{vS}\t{ds}"
      if !eqv then nDiff := nDiff+1
      if selfRef then throw (.userError s!"Self reference {c.name}")
      let alt := Name.num `AuditCopy nChecked
      let fresh := { info with name := alt, all := [alt] }
      match ker.addDeclCore 0 0 (.thmDecl fresh) (cancelTk? := none) with
      | .ok _ => nChecked := nChecked+1
      | .error ex => throw <| .userError <| (← ex.toMessageData {} |>.toString)
  out.flush
  IO.println s!"duplicated theorem occurrences rechecked under fresh names {nChecked}, unlike merged proof {nDiff}"
  IO.println s!"total occurrences with direct sorry {nSorry}"

unsafe def main (args : List String) : IO Unit := do
  let [target, input, dest] := args | throw (IO.userError "need target module, list of project modules and output")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} fun env =>
    inspectCopies env input dest
