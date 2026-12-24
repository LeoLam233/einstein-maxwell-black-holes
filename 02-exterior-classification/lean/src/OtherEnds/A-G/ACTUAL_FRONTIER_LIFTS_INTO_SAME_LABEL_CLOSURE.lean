import TOD6_OTHER_END_ACTUAL_PHYSICAL_CLOSED_ANNULUS_COMPACT_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The limiting label lies in the closure of the labels of the same
region, even when the projection has two possible labels above the
physical point. Compactness is needed only on the one closed annulus. -/
theorem other_end_actual_original_frontier_lifts_into_same_label_closure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (π : X → Y) (hπ : Continuous π) (K L : Set X) (hK : IsCompact K)
    (A : Set Y) (hRead : A ⊆ π '' (K ∩ L)) (p : Y) (hp : p ∈ closure A) :
    ∃ l ∈ K ∩ closure L, π l = p := by
  have hc : IsCompact (K ∩ closure L) := hK.inter_right isClosed_closure
  have hm : A ⊆ π '' (K ∩ closure L) :=
    hRead.trans (image_mono (fun _ h => ⟨h.1,subset_closure h.2⟩))
  exact closure_minimal hm (hc.image hπ).isClosed hp

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_frontier_lifts_into_same_label_closure

