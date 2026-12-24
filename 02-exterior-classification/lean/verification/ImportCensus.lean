import Lean
open Lean

/- Read the merged kernel table independently of the replay implementations.
   The replay trace emits one addition per inductive block, constructs the
   associated constructors and recursors and later cross-checks their records.
   Quotient primitives use one generic operation label. -/
def label (c : ConstantInfo) : String × String := match c with
  | .defnInfo _ => ("def", s!"defnDecl {c.name}")
  | .thmInfo _ => ("thm", s!"thmDecl {c.name}")
  | .opaqueInfo _ => ("opaque", s!"opaqueDecl {c.name}")
  | .axiomInfo _ => ("axiom", s!"axiomDecl {c.name}")
  | .quotInfo _ => ("quot", "quotDecl")
  | .inductInfo i => if i.all.head? == some c.name then
      ("ind", s!"inductDecl {i.all}") else ("ind", "member")
  | .ctorInfo _ => ("ctor","generated")
  | .recInfo _ => ("rec","generated")

def census (env : Environment) (path : String) : IO Unit := do
  let out ← IO.FS.Handle.mk path .write
  out.putStrLn "module\tname\tkind\tsafety\toperation\trawOccurrences"
  let mut mult : Std.HashMap Name Nat := {}
  let mut all := 0
  for m in env.header.moduleData do
    unless m.constNames == m.constants.map (·.name) do throw (.userError "broken module table")
    for n in m.constNames do
      all := all+1
      mult := mult.insert n (mult.getD n 0 + 1)
  let mut total := 0
  let mut safe := 0
  let mut ops := 0
  for (n,c) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | throw (.userError s!"missing owner {n}")
    let owner := env.header.moduleNames[i.toNat]!
    let flag := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"
    let (kind,action) := label c
    unless mult.contains n && n == c.name do throw (.userError s!"inventory loss {n}")
    let row := s!"{owner}\t{n}\t{kind}\t{flag}\t{action}\t{mult[n]!}"
    if row.contains '\n' || row.contains '\r' || (row.splitOn "\t").length != 6 then
      throw (.userError s!"unsupported name {n}")
    out.putStrLn row
    total := total+1
    if flag == "safe" then
      safe := safe+1
      if action != "member" && action != "generated" then ops := ops+1
  out.flush
  unless total == mult.size do throw (.userError s!"raw names {mult.size} merged {total}")
  IO.println s!"modules={env.header.moduleNames.size} raw={all} merged={total} safe={safe} predictedAdditions={ops}"
  IO.println "PASS every merged name comes from the loaded module inventory"

unsafe def main (args : List String) : IO Unit := do
  let [target,output] := args | throw (.userError "root module and output path required")
  initSearchPath (← findSysroot)
  withImportModules #[{module := target.toName}] {} (trustLevel := 0) fun env => census env output
