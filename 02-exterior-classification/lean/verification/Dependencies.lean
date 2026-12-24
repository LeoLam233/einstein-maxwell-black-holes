import Lean
open Lean
/- Read only. This program does not elaborate new declarations in the proof environment.
   It follows typed constants and bodies, including opaque values and inductive constructors,
   directly from the imported kernel table. No reuse of #print axioms extension entries. -/
def auditKind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "ctor"
  | .inductInfo _ => "ind"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def auditBody (c : ConstantInfo) : Array Name :=
  match c.value? (allowOpaque := true) with
  | some v => v.getUsedConstants
  | none => match c with
    | .inductInfo i => i.ctors.toArray
    | .recInfo i => i.all.toArray
    | .ctorInfo i => #[i.name]
    | _ => #[]

def auditClean (n : Name) :=
  ((n.toString.replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r"

def scanTable (env : Environment) (modsFile outFile : String) : IO Unit := do
  let project : Std.HashSet String := .ofArray (← IO.FS.lines modsFile)
  let modules := env.header.moduleNames
  let out ← IO.FS.Handle.mk outFile .write
  let metaOut ← IO.FS.Handle.mk (outFile ++ ".modules") .write
  metaOut.putStrLn "module\tdeclarations\tisModule\timports"
  let mut rawNames := 0
  let mut queue : Array Name := #[]
  let mut ids : Std.HashMap Name Nat := {}
  let mut nm := 0
  for m in modules, d in env.header.moduleData do
    let edges := String.intercalate " " (d.imports.toList.map (·.module.toString))
    metaOut.putStrLn s!"{m}\t{d.constNames.size}\t{d.isModule}\t{edges}"
    if project.contains m.toString then
      rawNames := rawNames + d.constNames.size
      nm := nm + 1
      out.putStrLn ("M\t" ++ m.toString ++ "\t" ++ String.intercalate " " (d.imports.toList.map (·.module.toString)))
      for n in d.constNames do
        unless ids.contains n do
          ids := ids.insert n queue.size
          queue := queue.push n
  metaOut.flush
  IO.println s!"raw project name occurrences {rawNames}"
  IO.println s!"environment modules {modules.size}, project modules {nm}, initial names {queue.size}"
  let ker := env.toKernelEnv
  let mut idx := 0
  let mut missing := 0
  while idx < queue.size do
    let n := queue[idx]!
    let cur := idx
    idx := idx+1
    let some c := ker.find? n | do
      out.putStrLn s!"X\t{cur}\t{auditClean n}"
      missing := missing+1
      continue
    let mod := match env.getModuleIdxFor? n with
      | some i => modules[i.toNat]!
      | none => Name.anonymous
    let flag := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"
    let mut line := s!"D\t{cur}\t{auditClean n}\t{mod}\t{auditKind c}\t{flag}"
    for group in #[c.type.getUsedConstants,auditBody c] do
      line := line.push '\t'
      for name in group do
        let id := ids.getD name queue.size
        if id == queue.size then
          ids := ids.insert name id
          queue := queue.push name
        line := (line ++ toString id).push ' '
    out.putStrLn line
  out.flush
  IO.println s!"inspected {idx} names indirection failures {missing}"

unsafe def main (args : List String) : IO Unit := do
  let [target, modsFile, outFile] := args | throw (IO.userError "need target module, module list and output")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} fun env =>
    scanTable env modsFile outFile
