import Lean
open Lean

/- Trace the module attribution and the actual merged theorem value separately.
The raw per-copy equality flags here also include a binder-sensitive comparison.
This diagnostic only reads the imported modules. -/
def inspectOrigins (env : Environment) (file dest : String) : IO Unit := do
  let names ← IO.FS.lines file
  let wanted : Std.HashSet String := .ofArray names
  let modules := env.header.moduleNames
  let ker := env.toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut repeated : Std.HashSet Name := {}
  let mut project := 0
  let mut rawCount := 0
  let mut thms := 0
  for m in modules, d in env.header.moduleData do
    if !wanted.contains m.toString then continue
    project := project+1
    for c in d.constants do
      rawCount := rawCount+1
      if c.isTheorem then thms := thms+1
      if seen.contains c.name then repeated := repeated.insert c.name
      seen := seen.insert c.name
  unless wanted.size == project && names.size == project do
    throw (.userError "Not every designated module was loaded")
  let mut allCopies : Std.HashMap Name (Array (Nat × Name × ConstantInfo)) := {}
  let mut order := #[]
  for m in modules, d in env.header.moduleData, pos in [:modules.size] do
    if !wanted.contains m.toString then continue
    for c in d.constants do
      unless repeated.contains c.name do continue
      if !allCopies.contains c.name then order := order.push c.name
      let xs := allCopies.getD c.name #[]
      allCopies := allCopies.insert c.name (xs.push (pos,m,c))
  let out ← IO.FS.Handle.mk dest .write
  out.putStrLn "name\trank\tcopies\tmodule\timportIndex\towner\tlastModule\tsameType\tbinderType\tsameProof\tbinderProof\ttypeHash64\tproofHash64\tmergedTypeHash64\tmergedProofHash64"
  let mut different := 0
  let mut hits := 0
  let mut mismatch := 0
  let mut differentBinder := 0
  for n in order do
    let some (.thmInfo winner) := ker.find? n | throw (.userError s!"Not merged as a theorem {n}")
    let some owner := env.getModuleIdxFor? n | throw (.userError s!"No attribution {n}")
    let xs := allCopies[n]!
    unless xs.size ≥ 2 && xs[0]!.1 == owner.toNat do throw (.userError s!"First import mismatch {n}")
    let (_,lastMod,lastVal) := xs.back!
    let .thmInfo lastVal := lastVal | throw (.userError s!"Not a theorem {n}")
    unless winner.type.equal lastVal.type && winner.value.equal lastVal.value do
      throw (.userError s!"Merged type or proof not identical to the last theorem occurrence {n}")
    let ownerName := modules[owner.toNat]!
    for (pos,m,c) in xs, j in [:xs.size] do
      let .thmInfo v := c | throw (.userError s!"Not a theorem occurrence {n}")
      let eqt := v.type == winner.type
      let eqp := v.value == winner.value
      let sameT := v.type.equal winner.type
      let sameP := v.value.equal winner.value
      unless eqt && v.levelParams == winner.levelParams && v.all == winner.all do
        throw (.userError s!"Incompatible blocks {n}")
      if !eqp then different := different+1
      if !sameP then differentBinder := differentBinder+1
      if pos == owner.toNat && !eqp then
        mismatch := mismatch+1
        IO.println s!"First proof differs from merged proof: {n}"
      hits := hits+1
      out.putStrLn s!"{n}\t{j+1}\t{xs.size}\t{m}\t{pos}\t{ownerName}\t{lastMod}\t{eqt}\t{sameT}\t{eqp}\t{sameP}\t{hash v.type}\t{hash v.value}\t{hash winner.type}\t{hash winner.value}"
  out.flush
  unless hits == rawCount-seen.size+repeated.size && order.size == repeated.size do
    throw (.userError "Incomplete inventory")
  IO.println s!"projectModules={project} raw={rawCount} proofs={thms} names={repeated.size} copies={hits} otherProofs={different} otherBinderSensitive={differentBinder} ownerDifferent={mismatch}"
  IO.println "PASS module index gives the first occurrence and merged type and proof equal the last occurrence including binder names"

unsafe def main (args : List String) : IO Unit := do
  let [target, modules, dest] := args | throw (.userError "need target, module list, output table")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} (trustLevel := 0) fun env =>
    inspectOrigins env modules dest
