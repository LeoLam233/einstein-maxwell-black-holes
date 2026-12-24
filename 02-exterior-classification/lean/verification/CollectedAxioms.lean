import C30RPublishedAndActualSectionEndAcceptance
import Lean

/-! A cross-check using the same axiom collector as Lean's #print axioms.
The graph audit separately walks raw terms without trusting this extension. -/
open Lean

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
run_cmd do
  let env ← getEnv
  let some dst ← IO.getEnv "C30R_AXIOM_REPORT" | throwError "Set C30R_AXIOM_REPORT"
  let mods : Std.HashSet String := .ofArray (← IO.FS.lines "verification/modules.txt")
  let out ← IO.FS.Handle.mk dst .write
  out.putStrLn "name\tmodule\ttheorem\taxioms\tselectionLine\tselectionColumn\trangeStart\trangeEnd"
  let mut seen : Std.HashSet Name := {}
  let mut nThms := 0
  let mut modCount := 0
  let mut nonempty := 0
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if !mods.contains m.toString then continue
    modCount := modCount+1
    for n in d.constNames do
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.toKernelEnv.find? n | throwError "Missing {n}"
      let some j := env.getModuleIdxFor? n | throwError "Missing origin {n}"
      let owner := env.header.moduleNames[j.toNat]!
      let axs ← collectAxioms n
      for a in axs do
        unless allowed.contains a do throwError "Forbidden axiom {a} in {n}"
      if !axs.isEmpty then nonempty := nonempty+1
      let isThm := match c with | .thmInfo _ => true | _ => false
      if isThm then nThms := nThms+1
      let name := ((n.toString.replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r"
      let text := String.intercalate "," (axs.toList.map (·.toString))
      let location := match ← findDeclarationRangesCore? n with
        | some r => s!"{r.selectionRange.pos.line}\t{r.selectionRange.pos.column}\t{r.range.pos.line}\t{r.range.endPos.line}"
        | none => "\t\t\t"
      out.putStrLn s!"{name}\t{owner}\t{isThm}\t{text}\t{location}"
  out.flush
  unless modCount == mods.size && nThms >= 48551 do throwError "Incomplete project coverage"
  IO.println s!"PASS Lean.collectAxioms modules={modCount} declarations={seen.size} theorems={nThms} nonempty={nonempty}"
