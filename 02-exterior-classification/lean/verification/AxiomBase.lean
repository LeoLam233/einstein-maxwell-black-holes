import Lean
open Lean

/- Load Init using only the pinned distribution. Keep it separate from the
   project import. The names of the axioms alone would not establish their types.
   Also record the actual resolver paths for the complete module inventory. -/

#print propext
#print Classical.choice
#print Quot.sound

def findOwner (env : Environment) (n : Name) : IO Name := do
  let some j := env.getModuleIdxFor? n | throw (.userError s!"No owner for {n}")
  return env.header.moduleNames[j.toNat]!

def verifyBasis (base curr : Environment) (file : String) : IO Unit := do
  let axioms : Array (Name × Name) :=
    #[(`propext,`Init.Core),(`Classical.choice,`Init.Prelude),(`Quot.sound,`Init.Prelude)]
  let quotients : Array (Name × Name) :=
    #[(`Quot,`Init.Prelude),(`Quot.mk,`Init.Prelude),(`Quot.ind,`Init.Prelude),(`Quot.lift,`Init.Prelude)]
  for (n,m) in axioms ++ quotients do
    let some a := base.toKernelEnv.find? n | throw (.userError s!"Missing in stock Init {n}")
    let some b := curr.toKernelEnv.find? n | throw (.userError s!"Missing in target {n}")
    unless a.name == n && b.name == n && a.levelParams == b.levelParams && a.type == b.type &&
        !a.isUnsafe && !b.isUnsafe && !a.isPartial && !b.isPartial &&
        !b.type.hasSorry && !b.type.hasMVar && !b.type.hasFVar && !b.type.hasLooseBVars &&
        (← findOwner base n) == m && (← findOwner curr n) == m do
      throw (.userError s!"Basis mismatch {n}")
    if axioms.contains (n,m) then
      unless a.isAxiom && b.isAxiom do throw (.userError s!"Axiom kind {n}")
    else
      let .quotInfo _ := a | throw (.userError s!"Not a quotient primitive {n}")
      let .quotInfo _ := b | throw (.userError s!"Not a quotient primitive {n}")
    let mut hits := 0
    for mod in curr.header.moduleNames, d in curr.header.moduleData do
      if !d.constNames.contains n then continue
      for c in d.constants do
        if c.name == n then
          hits := hits + 1
          unless mod == m && c.type == a.type && c.levelParams == a.levelParams do
            throw (.userError s!"Shadowed {n}")
    unless hits == 1 do throw (.userError s!"Copies of {n}: {hits}")
    IO.println s!"PASS {n} owner={m} occurrences={hits} levels={b.levelParams} type={b.type}"
  let out ← IO.FS.Handle.mk file .write
  out.putStrLn "module\tobject"
  for m in curr.header.moduleNames do
    let path ← findOLean m
    out.putStrLn s!"{m}\t{path}"
  out.flush
  IO.println s!"PASS isolated standard axioms and quotient primitives, {curr.header.moduleNames.size} resolved modules"

unsafe def main (args : List String) : IO Unit := do
  let [target, output] := args | throw (.userError "module and resolver table expected")
  let root ← findSysroot
  searchPathRef.set (← getBuiltinSearchPath root)
  IO.println s!"Init-only search path {← searchPathRef.get}"
  withImportModules #[{module := `Init}] {} (trustLevel := 0) fun base => do
    initSearchPath root
    withImportModules #[{module := target.toName}] {} (trustLevel := 0) fun curr =>
      verifyBasis base curr output
