import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Agreement of two descriptions of one original local exterior
side transfers closure membership throughout a common open window.
Equality of closures globally is neither needed nor asserted. -/
theorem other_end_actual_locally_same_side_has_locally_same_closure
    {X : Type*} [TopologicalSpace X] {p : X} (A B : Set X)
    (h : ∀ᶠ x in 𝓝 p, x ∈ A ↔ x ∈ B) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ closure A ↔ x ∈ closure B := by
  have ht : {x | x ∈ A ↔ x ∈ B} ∈ 𝓝 p := h
  obtain ⟨U,hU,hOpen,hp⟩ := mem_nhds_iff.mp ht
  refine ⟨U,hOpen,hp,?_⟩
  intro x hx
  have hEq : 𝓝[A] x = 𝓝[B] x := by
    apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact propext (hU hy)
  rw [mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhdsWithin_neBot,hEq]

end EMClassification
#print axioms EMClassification.other_end_actual_locally_same_side_has_locally_same_closure