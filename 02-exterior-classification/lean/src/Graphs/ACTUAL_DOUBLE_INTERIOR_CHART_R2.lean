import TOD4_GRAPH_ACTUAL_DOUBLE_SIGNED_COLLAR_R6

/-! An original interior chart embeds in one physical copy of the
double with its unchanged coordinates. The strict signed condition
removes the opposite copy without adding any points at the join. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

variable {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]

def actualFillingDoubleOpenSide (d : B→ℝ) (s : Bool) (z : ActualFillingDouble d) : Prop :=
  if s then 0<z.val.1 else z.val.1<0

theorem actualFillingDouble_open_side_isOpen (d : B→ℝ) (s : Bool) :
    IsOpen {z : ActualFillingDouble d|actualFillingDoubleOpenSide d s z} := by
  cases s
  · exact isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  · exact isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

def actualFillingDouble_interior_chart
    (d : B→ℝ) (D : Continuous d) (d₀ : ∀ x,0≤d x) (s : Bool)
    (e : OpenPartialHomeomorph B Z) (P : ∀ x∈e.source,0<d x) :
    OpenPartialHomeomorph (ActualFillingDouble d) Z := by
  let U : Set (ActualFillingDouble d) := {z|z.val.2∈e.source ∧ actualFillingDoubleOpenSide d s z}
  let F := fun z : ActualFillingDouble d=>e z.val.2
  let G := fun y : Z=>actualFillingDoubleIncl d s (e.symm y)
  refine
    { toPartialEquiv :=
        { toFun:=F, invFun:=G, source:=U, target:=e.target, map_source':=fun z h=>e.map_source h.1,
          map_target':=?_,left_inv':=?_,right_inv':=?_ }
      open_source:=(e.open_source.preimage (continuous_snd.comp continuous_subtype_val)).inter
        (actualFillingDouble_open_side_isOpen d s)
      open_target:=e.open_target
      continuousOn_toFun:=?_
      continuousOn_invFun:=?_ }
  · intro y hy
    have S := e.map_target hy
    have Q := P _ S
    refine ⟨S,?_⟩
    cases s <;> simp [actualFillingDoubleOpenSide,G,actualFillingDoubleIncl,actualFillingDoubleCopies,Q]
  · intro z hz
    apply Subtype.ext
    have Z := e.left_inv hz.1
    have x := actualFillingDouble_abs_coordinate d d₀ z
    change (actualFillingDoubleCopies d s (e.symm (e z.val.2)))=z.val
    rw [Z]
    apply Prod.ext
    swap
    · rfl
    have sign := hz.2
    cases s
    · change z.val.1<0 at sign
      change -d z.val.2=z.val.1
      rw [←x,abs_of_neg sign,neg_neg]
    · change 0<z.val.1 at sign
      change d z.val.2=z.val.1
      rw [←x,abs_of_pos sign]
  · intro y hy
    exact e.right_inv hy
  · exact e.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun _ h=>h.1)
  · exact (actualFillingDouble_incl_continuous d D s).comp_continuousOn e.continuousOn_symm

theorem actualFillingDouble_interior_same_sheet (d : B→ℝ)
    (D : Continuous d) (d₀ : ∀ x,0≤d x) (s : Bool)
    (e : OpenPartialHomeomorph B Z) (P : ∀ x∈e.source,0<d x) (x : B) (hx : x∈e.source) :
    let W := actualFillingDouble_interior_chart d D d₀ s e P
    actualFillingDoubleIncl d s x∈W.source ∧ W (actualFillingDoubleIncl d s x)=e x := by
  intro W
  constructor
  · change x∈e.source ∧ actualFillingDoubleOpenSide d s (actualFillingDoubleIncl d s x)
    refine ⟨hx,?_⟩
    have Q := P x hx
    cases s <;> simp [actualFillingDoubleOpenSide,actualFillingDoubleIncl,actualFillingDoubleCopies,Q]
  · rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingDouble_interior_chart
#print axioms EMClassification.Tod4.actualFillingDouble_interior_same_sheet
