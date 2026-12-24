import Lean
open Lean

/- Emit every leaf where the two explicit declarations differ. -/
partial def leaves (p : String) (x y : Expr) : IO Unit := do
  if x.equal y then return
  match x,y with
  | .app f a, .app g b =>
    leaves (p++".f") f g
    leaves (p++".a") a b
  | .lam u a b bi, .lam v c d bj
  | .forallE u a b bi, .forallE v c d bj =>
    if u != v then IO.println s!"binder {p} {u} => {v}"
    if bi != bj then IO.println s!"binderInfo {p} {repr bi} => {repr bj}"
    leaves (p++".dom") a c
    leaves (p++".body") b d
  | .letE u a b e h, .letE v c d f k =>
    if u != v then IO.println s!"binder {p} {u} => {v}"
    if h != k then IO.println s!"let flag {p} {h} => {k}"
    leaves (p++".dom") a c
    leaves (p++".value") b d
    leaves (p++".body") e f
  | .mdata m e, .mdata n f =>
    if m != n then IO.println s!"data {p} {repr m} => {repr n}"
    leaves (p++".data") e f
  | .proj u i e, .proj v j f =>
    if u != v || i != j then IO.println s!"projection {p} {u}.{i} => {v}.{j}"
    leaves (p++".proj") e f
  | .lit (.natVal i),.lit (.natVal j) => IO.println s!"nat {p} {i} => {j}"
  | _,_ => IO.println s!"other {p} {x} => {y}"

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (.userError "run from the project root")
  let n := Name.str (Name.str (Name.str Name.anonymous "EMClassification") "ClassificationInput") "actualFixedSphereConnectors_compactDiamond"
  let getThm (src : String) := do
    let (data,_) ← readModuleData (".lake/build/lib/lean/" ++ src ++ ".olean")
    let some (.thmInfo val) := data.constants.find? (·.name == n) | throw (IO.userError s!"Missing {n} in {src}")
    return val
  let earlier ← getThm "DOC_ACTUAL_FIXED_SPHERE_CONNECTOR_WINDOW"
  let later ← getThm "DOC_ACTUAL_FIRST_ARRIVAL_WINDOW"
  unless earlier.levelParams == later.levelParams && earlier.all == later.all &&
      earlier.type == later.type && earlier.value == later.value &&
      !earlier.type.equal later.type && !earlier.value.equal later.value do
    throw (.userError "Unexpected expression comparison")
  IO.println s!"Declaration {n}"
  leaves "type" earlier.type later.type
  leaves "proof" earlier.value later.value
  IO.println "PASS both explicit theorem occurrences have equal types and proofs modulo binder information. See the leaf list above."
