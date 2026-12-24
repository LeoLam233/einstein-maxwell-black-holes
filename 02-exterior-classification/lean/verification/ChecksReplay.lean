import Lean
import Lean.Replay
open Lean

/- Reconstruct an environment containing only the constants reachable from the
   declared roots. Reject any additional axiom before replay. Do not give the
   empty kernel access to previous constants or imported extension state. -/
def checkIsolated (env : Environment) (seeds : Array Name) : IO Unit := do
  let ker := env.toKernelEnv
  let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut q := seeds
  let mut seen : Std.HashSet Name := .ofArray seeds
  let mut i := 0
  while i < q.size do
    let n := q[i]!
    i := i+1
    let some c := ker.find? n | throw (.userError s!"Missing {n}")
    if c.isPartial || c.isUnsafe || n == `sorryAx then
      throw (.userError s!"Disallowed constant {n}")
    if let .axiomInfo _ := c then
      unless ok.contains n do throw (.userError s!"Disallowed axiom {n}")
      IO.println s!"allowed axiom {n}"
    selected := selected.insert n c
    let mut deps := c.getUsedConstantsAsSet
    if let .inductInfo v := c then
      for j in v.all do deps := deps.insert j
    for j in deps do
      if !seen.contains j then
        q := q.push j
        seen := seen.insert j
  let fresh := (← mkEmptyEnvironment).toKernelEnv
  IO.println s!"Replay {selected.size} declarations for {seeds.size} targets in an empty kernel"
  (← IO.getStdout).flush
  for n in seeds ++ ok ++ #[`sorryAx] do
    if (fresh.find? n).isSome then throw (.userError s!"Already present {n}")
  let verified ← fresh.replay selected
  for n in ok do
    let some (.axiomInfo _) := verified.find? n | throw (.userError s!"Missing expected axiom {n}")
  for n in #[`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat] do
    if (verified.find? n).isSome then throw (.userError s!"Disallowed axiom present {n}")
  for n in q do
    let some c := verified.find? n | throw (.userError s!"Not replayed {n}")
    unless c.type == selected[n]!.type do throw (.userError s!"Type mismatch {n}")
  for n in seeds do
    let some (.thmInfo _) := verified.find? n | throw (.userError s!"Missing final theorem {n}")
    IO.println s!"verified {n}"
  IO.println s!"OK {q.size} selected constants accounted for, no sorryAx present"

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (.userError "list the project theorem names")
  initSearchPath (← findSysroot)
  let extra : Array Name := #[`RawCut, `Intrinsic, `Reduction, `ClosedEnds, `Unique, `Spin, `Representative, `Barriers,
    `Consequences, `Endpoint, `Joint, `Coverage, `EndDirections, `EndApplication, `Readback]
  withImportModules #[{module := `Readback}] {} (trustLevel := 0) fun env => do
    let mut seeds := args.toArray.map String.toName
    let mut modules := 0
    for m in env.header.moduleNames, d in env.header.moduleData do
      unless extra.contains m do continue
      modules := modules+1
      let mut cnt := 0
      for c in d.constants do
        if c.type.hasSorry || (c.value? (allowOpaque := true)).any (·.hasSorry) then
          throw (.userError s!"Unexpected placeholder in {c.name}")
        if let .axiomInfo _ := c then throw (.userError s!"Axiom in {m}")
        if let .thmInfo _ := c then
          seeds := seeds.push c.name
          cnt := cnt+1
      IO.println s!"additional module {m} theorem occurrences={cnt}"
      if cnt == 0 then throw (.userError s!"No test theorem in {m}")
    unless modules == extra.size do throw (.userError "Incomplete additional modules")
    checkIsolated env seeds
