import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens

/-! The regular normal is not the old logarithmic radial variable.
Its small closed sublevels are nonetheless closed in the original Q:
one earlier true raw closed tail lies entirely in the actual regular
positive collar, and the regular radius bounds the same raw radius
from above. Thus the proof never glues a raw angular phase at zero. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_regular_positive_finite_collar_has_its_own_closed_small_radius_sets_from_the_cofinal_old_physical_tail
    {Q C : Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (U : TopologicalSpace.Opens Q) (a b : ℝ) (bp : 0<b)
    (e : U≃ₜ C×Ioo (0:ℝ) a) (raw : ℝ→Set Q) (mono : Monotone raw)
    (closed : ∀r,0<r → r<b → IsClosed (raw r))
    (entered : raw b⊆(U : Set Q))
    (same : ∀q : U,q.val∈raw ((e q).2.val)) :
    ∃ d : ℝ, 0<d ∧ ∀r : ℝ,0<r → r<d → IsClosed {q : Q | ∃h:q∈U,((e ⟨q,h⟩).2.val)≤r} := by
  refine ⟨b,bp,?_⟩
  intro r rp rb
  let K := raw r
  have kc : IsClosed K := closed r rp rb
  have ku : K⊆(U : Set Q) := (mono rb.le).trans entered
  let j (x : K) : U := ⟨x.val,ku x.property⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  let f (x : K) := ((e (j x)).2.val)
  have fc : Continuous f :=
    (continuous_subtype_val.comp continuous_snd).comp (e.continuous.comp jc)
  let V : Set K := {x : K | f x≤r}
  have vc : IsClosed V := isClosed_le fc continuous_const
  have vC : IsClosed ((Subtype.val : K→Q) '' V) :=
    kc.isClosedEmbedding_subtypeVal.isClosedMap _ vc
  have E : ((Subtype.val : K→Q) '' V)={q : Q | ∃h:q∈U,((e ⟨q,h⟩).2.val)≤r} := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(j x).property,hx⟩
    · rintro ⟨qu,le⟩
      let x : K := ⟨q,mono le (same ⟨q,qu⟩)⟩
      exact ⟨x,le,rfl⟩
  rwa [←E]

#print axioms the_same_regular_positive_finite_collar_has_its_own_closed_small_radius_sets_from_the_cofinal_old_physical_tail
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
