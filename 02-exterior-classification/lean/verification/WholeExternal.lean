import Lean
import Lean4Lean.Replay
open Lean

/-! Select the actual project modules from the source inventory and reconstruct their
complete safe dependency closure using the independent Lean4Lean implementation in an empty environment. Every raw module entry is
inspected before merging. No repaired declaration is supplied separately. -/

def permittedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
def banned : Array Name := #[`sorryAx, `Lean.sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat,
  `ofReduceBool, `ofReduceNat]

def inspectExpr (n : Name) (e : Expr) : IO Unit := do
  if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
    throw (.userError s!"Open term or placeholder in {n}")
  for d in e.getUsedConstants do
    if banned.contains d then throw (.userError s!"Forbidden {d} referenced in {n}")

def inspectInfo (c : ConstantInfo) : IO Unit := do
  inspectExpr c.name c.type
  if let some v := c.value? (allowOpaque := true) then inspectExpr c.name v

def verifyWhole (env : Environment) (modulesPath output : String) : IO Unit := do
  let moduleNames ← IO.FS.lines modulesPath
  let mods : Std.HashSet String := .ofArray moduleNames
  unless mods.size == moduleNames.size && mods.size == 12264 do
    throw (.userError "Bad inventory")
  let ker := env.toKernelEnv
  let mut rawCount := 0
  let mut modules := 0
  let mut rawProofs := 0
  let mut safe : Std.HashSet Name := {}
  let mut proofs : Std.HashSet Name := {}
  let mut impl : Std.HashSet Name := {}
  let mut repeats : Std.HashSet Name := {}
  let mut otherDeps : Std.HashSet Name := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if !mods.contains m.toString then continue
    modules := modules+1
    unless d.constNames == d.constants.map (·.name) do
      throw (.userError s!"Module data mismatch {m}")
    for c in d.constants do
      rawCount := rawCount+1
      let n := c.name
      inspectInfo c
      let some selected := ker.find? n | throw (.userError s!"Missing {n}")
      unless selected.type == c.type && selected.levelParams == c.levelParams do
        throw (.userError s!"Nonidentical type {n}")
      if let .axiomInfo _ := c then throw (.userError s!"Project axiom {n}")
      if c.isPartial || c.isUnsafe then
        unless c.isPartial && !c.isUnsafe && n.toString.endsWith "._unsafe_rec" do
          throw (.userError s!"Unexplained implementation {n}")
        impl := impl.insert n
        continue
      if let .thmInfo _ := c then
        rawProofs := rawProofs+1
        proofs := proofs.insert n
      if safe.contains n then
        unless proofs.contains n do throw (.userError s!"Duplicate non-proof {n}")
        repeats := repeats.insert n
      safe := safe.insert n
      if (selected.value? (allowOpaque := true)) != (c.value? (allowOpaque := true)) then
        for u in c.getUsedConstantsAsSet do otherDeps := otherDeps.insert u
  unless modules == mods.size && safe.size >= 82298 && proofs.size >= 48551 && impl.size == 59 do
    throw (.userError "Incomplete coverage")
  IO.println s!"modules={modules} raw={rawCount} unique={safe.size+impl.size} safe={safe.size} theoremNames={proofs.size} theoremOccurrences={rawProofs}"
  IO.println s!"generated partial implementation definitions={impl.size} repeated theorem names={repeats.size}"
  let mut q := safe.toArray
  let mut seen := safe
  for n in otherDeps.toArray do
    unless seen.contains n do
      seen := seen.insert n
      q := q.push n
  let mut i := 0
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while i < q.size do
    let n := q[i]!
    i := i+1
    let some c := ker.find? n | throw (.userError s!"Unresolved {n}")
    if banned.contains n || c.isUnsafe || c.isPartial || impl.contains n then
      throw (.userError s!"Disallowed dependency {n}")
    if !safe.contains n then inspectInfo c
    if let .axiomInfo _ := c then
      unless permittedAxioms.contains n do throw (.userError s!"Additional axiom {n}")
      IO.println s!"allowed axiom {n}"
    selected := selected.insert n c
    let mut deps := c.getUsedConstantsAsSet
    if let .inductInfo v := c then
      for j in v.all do deps := deps.insert j
    for j in deps do
      if !seen.contains j then
        q := q.push j
        seen := seen.insert j
  let fresh : Lean.Kernel.Environment := .empty `C30RPublishedAndActualSectionEndAcceptance (stage₁ := false)
  for n in q ++ banned do
    if (fresh.find? n).isSome then throw (.userError s!"Already present {n}")
  IO.println s!"replaying {selected.size} distinct declarations from an empty kernel"
  (← IO.getStdout).flush
  let ctx : Lean4Lean.Replay.Context := { newConstants := selected, verbose := true, checkQuot := true }
  let (added,checked) ← Lean4Lean.Replay.replay ctx fresh
  IO.println s!"Lean4Lean independently checked {added} additions before copies"
  let output ← IO.FS.Handle.mk output .write
  output.putStrLn "name\tproject\ttheorem\ttypeHash64\tvalueHash64"
  for n in q do
    let some c := checked.find? n | throw (.userError s!"Not replayed {n}")
    let prev := selected[n]!
    unless c.type == prev.type && c.levelParams == prev.levelParams &&
        c.value? (allowOpaque := true) == prev.value? (allowOpaque := true) do
      throw (.userError s!"Changed type or value {n}")
    let isThm := match c with | .thmInfo _ => true | _ => false
    if safe.contains n && isThm != proofs.contains n then throw (.userError s!"Kind changed {n}")
    let name := ((n.toString.replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r"
    let valueHash := ((c.value? (allowOpaque := true)).map (fun v => toString (hash v))).getD "-"
    output.putStrLn s!"{name}\t{safe.contains n}\t{isThm}\t{hash c.type}\t{valueHash}"
  output.flush
  for n in permittedAxioms do
    let some (.axiomInfo _) := checked.find? n | throw (.userError s!"Missing axiom {n}")
  for n in banned ++ impl.toArray do
    if (checked.find? n).isSome then throw (.userError s!"Unexpected {n} present")
  IO.println s!"PASS {q.size} types and available bodies rechecked, {proofs.size} project theorem names accounted for"
  let mut copies := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless mods.contains m.toString do continue
    for c in d.constants do
      unless repeats.contains c.name do continue
      let .thmInfo info := c | throw (.userError s!"Duplicate non-proof {c.name}")
      let alt := Name.num `C30RRecheckedCopy copies
      for dep in c.getUsedConstantsAsSet do
        if dep == c.name || (checked.find? dep).isNone then
          throw (.userError s!"Invalid dependence of {c.name} on {dep}")
      let renamed := {info with name := alt, all := [alt]}
      match Lean4Lean.addDecl checked (.thmDecl renamed) true with
      | .ok extended =>
        let some (.thmInfo accepted) := extended.find? alt | throw (.userError "Proof missing")
        unless accepted.type == info.type && accepted.value == info.value do
          throw (.userError s!"Proof changed {c.name}")
        copies := copies+1
      | .error ex => throw <| .userError <| (← ex.toMessageData {} |>.toString)
  unless rawProofs == proofs.size - repeats.size + copies do
    throw (.userError "Not every raw proof was accounted for")
  IO.println s!"PASS every copy of each repeated theorem was checked against the clean kernel. copies={copies}"
  IO.println "PASS no withheld theorem, no separate replacement, no project axiom, no sorryAx, no other trust dependency"

unsafe def main (args : List String) : IO Unit := do
  let [target, modulesPath, output] := args | throw (.userError "module, module inventory and output path expected")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} (trustLevel := 0) fun env =>
    verifyWhole env modulesPath output
