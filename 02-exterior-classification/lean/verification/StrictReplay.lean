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
  let target :: seeds := args | throw (.userError "supply module and theorem names")
  if seeds.isEmpty then throw (.userError "need at least one theorem name")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} fun env =>
    checkIsolated env (seeds.toArray.map String.toName)
