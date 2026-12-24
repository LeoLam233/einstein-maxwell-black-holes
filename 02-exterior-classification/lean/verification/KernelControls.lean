import Lean
import Lean4Lean.Replay
open Lean

/- Sensitivity tests, never used by the target module. Add an in-memory
   copy under a previously absent name to an immutable imported environment.
   Both implementations must accept exactly the real terms, reject copies
   with a wrong proof and report the missing constant in every severed edge.
   Each temporary environment is discarded at once. -/

abbrev KEnv := Lean.Kernel.Environment
abbrev KResult := Except Lean.Kernel.Exception KEnv
def putCopy (ext : Bool) (e : KEnv) (t : TheoremVal) : KResult :=
  if ext then Lean4Lean.addDecl e (.thmDecl t) true
  else e.addDeclCore 0 0 (.thmDecl t) (cancelTk? := none)

def trial (e : KEnv) (table : Std.HashMap String Name) (tag : String) (edges : List String) : IO Unit := do
  let n := table[tag]!
  let some (.thmInfo t) := e.find? n | throw (.userError s!"not a theorem {n}")
  let alt := Name.str `C30RDisposableProbe tag
  let absent := Name.str `C30RUnavailableDependency tag
  unless (e.find? alt).isNone && (e.find? absent).isNone do throw (.userError "test name already present")
  if t.value.hasSorry || t.type.hasSorry then throw (.userError "placeholder in input")
  let copy := { t with name := alt, all := [alt] }
  IO.println s!"examining {tag} {n}"
  for ext in [false,true] do
    let label := if ext then "Lean4Lean" else "Lean"
    match putCopy ext e copy with
    | .ok accepted =>
      let some (.thmInfo actual) := accepted.find? alt | throw (.userError "missing theorem")
      unless actual.type.equal t.type && actual.value.equal t.value && actual.levelParams == t.levelParams do
        throw (.userError "term changed")
      IO.println s!"ACCEPT {label} {tag} unchanged type and proof"
    | .error _ => throw (.userError s!"rejected unmodified copy {label} {tag}")
    match putCopy ext e {copy with value := mkConst ``True.intro} with
    | .ok _ => throw (.userError s!"accepted wrong body {label} {tag}")
    | .error (.declTypeMismatch ..) => IO.println s!"REJECT {label} {tag} wrong proof declTypeMismatch"
    | .error _ => throw (.userError s!"unexpected rejection class {label} {tag}")
    for dest in edges do
      let downstream := table[dest]!
      unless t.value.getUsedConstants.contains downstream do
        throw (.userError s!"not a direct proof edge {tag} {dest}")
      let changed := t.value.replace fun expr => match expr with
        | .const c us => if c == downstream then some (mkConst absent us) else none
        | _ => none
      unless changed.getUsedConstants.contains absent && !changed.getUsedConstants.contains downstream do
        throw (.userError s!"incomplete edge removal {tag} {dest}")
      match putCopy ext e {copy with value := changed} with
      | .ok _ => throw (.userError s!"accepted missing input {label} {tag} {dest}")
      | .error (.unknownConstant _ missing) =>
        unless missing == absent do throw (.userError s!"different missing declaration {missing}")
        IO.println s!"REJECT {label} {tag} -> {dest} interrupted proof edge unknownConstant {missing}"
      | .error _ => throw (.userError s!"unexpected edge rejection class {label} {tag} {dest}")
  unless (e.find? alt).isNone && (e.find? absent).isNone do throw (.userError "environment modified")

unsafe def main (args : List String) : IO Unit := do
  let [root,targets] := args | throw (.userError "expected project root module and target map")
  let mut table : Std.HashMap String Name := {}
  for row in ← IO.FS.lines targets do
    let [tag,n] := row.splitOn "\t" | throw (.userError "bad target list")
    table := table.insert tag n.toName
  unless table.size == 9 do throw (.userError "expected nine primary targets")
  table := table.insert "D" `EMClassification.OriginalCutEnds.closed_of_hypothesis_iii
  let controls := [("S",[]),("C",[]),("K",["C"]),("D",["K"]),("R",["K"]),
    ("M",[]),("P",["D","M","R"]),("E1",[]),("E2",["E1"]),("T",["D","E2"])]
  initSearchPath (← findSysroot)
  withImportModules #[{module := root.toName}] {} (trustLevel := 0) fun env => do
    for (n,ds) in controls do trial env.toKernelEnv table n ds
    IO.println "PASS each implementation accepted 10 exact copies and rejected 10 incorrect bodies and 9 broken proof edges."
    IO.println "No test declaration was written to any module."
