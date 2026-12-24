import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3
import TOD6_OTHER_END_ACTUAL_EPIGRAPH_STAYS_IN_SAME_CUT_COMPONENT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- A projected root outside its open side is outside the original
exterior, not merely outside the chosen branch. If it were interior,
its persisted branch label would be the full neighborhood filter. -/
theorem other_end_actual_same_persistent_side_root_is_true_boundary
    {M : Type*} [TopologicalSpace M] (E A W : Set M) (p : M)
    (hPers : ∀ q ∈ closure A ∩ W, A ∈ originalExteriorSideLabels E q)
    (hCl : p ∈ closure A) (hpW : p ∈ W) (hpA : p ∉ A) :
    p ∉ E := by
  intro hpE
  let q : OriginalExteriorSideGerm (originalExteriorSideLabels E) :=
    OriginalExteriorSideGerm.sideSection A W hPers ⟨p,hCl,hpW⟩
  have hP : q.point ∈ E := hpE
  have hG := original_exterior_interior_all_label_filters_are_actual_nhds E q hP
  have hA : A ∈ q.germ := self_mem_nhdsWithin
  rw [hG] at hA
  exact hpA (mem_of_mem_nhds hA)

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_persistent_side_root_is_true_boundary
