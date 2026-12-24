import Lean
open Lean

/- The imported axiom table is an optimization. withImportModules does not
   run extension finalizers. Ask the stock collector about each individual
   root with a fresh collector state and no imported axiom summaries.
   Match private names by the actual Name objects in the raw modules. -/

def independentCollection (env : Environment) (input dest : String) : IO Unit := do
  let rows ← IO.FS.lines input
  let requests : Std.HashSet String := .ofArray rows
  unless requests.size == rows.size && !requests.isEmpty do
    throw (.userError "Empty or duplicate request")
  let mut actual : Std.HashMap String Name := {}
  for data in env.header.moduleData do
    for n in data.constNames do
      if requests.contains n.toString then
        if let some m := actual[n.toString]? then
          unless m == n do throw (.userError s!"Ambiguous {m}")
        actual := actual.insert n.toString n
  let out ← IO.FS.Handle.mk dest .write
  out.putStrLn "name\taxioms"
  let ctx : Core.Context := { fileName := input, fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  for txt in rows do
    let some n := actual[txt]? | throw (.userError s!"Missing {txt}")
    let some _ := env.toKernelEnv.find? n | throw (.userError s!"Unresolved {n}")
    let axs ← Core.CoreM.toIO' (collectAxioms n) ctx { env }
    let s := String.intercalate "," (axs.toList.map (·.toString))
    IO.println s!"Independent collector {n} = {s}"
    out.putStrLn s!"{txt}\t{s}"
    out.flush
    unless axs.all (fun a => #[`propext,`Classical.choice,`Quot.sound].contains a) do
      throw (.userError s!"Unexpected axiom in {n}")
  IO.println s!"PASS stock collector on {rows.size} separate roots without imported summaries"

unsafe def main (args : List String) : IO Unit := do
  let [target,input,dest] := args | throw (.userError "module, input and result file expected")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} (trustLevel := 0) fun env =>
    independentCollection env input dest
