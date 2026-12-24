import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_TWO_QUADRANT_LABELS_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- A continuous path of the actual stationary action stays on the
same local exterior side as long as it remains inside the fixed
two-side physical chart. No manifold completeness is used here. -/
theorem original_actual_labeled_side_persists_along_continuous_stationary_arc
    (V W : Set X) (hV : IsOpen V) (hW : IsOpen W) (hDis : Disjoint V W)
    (f : ℝ → X) (a b : ℝ)
    (hcon : ContinuousOn f (Icc a b))
    (hMap : MapsTo f (Icc a b) (V ∪ W))
    (s : ℝ) (hs : s ∈ Icc a b) (hStart : f s ∈ V) :
    MapsTo f (Icc a b) V := by
  have hPre := (convex_Icc a b).isPreconnected.image f hcon
  have hUnion : f '' Icc a b ⊆ V ∪ W := image_subset_iff.mpr hMap
  intro t ht
  rcases hMap ht with hv|hw
  · exact hv
  · have hHitV : ((f '' Icc a b) ∩ V).Nonempty := ⟨f s,⟨s,hs,rfl⟩,hStart⟩
    have hHitW : ((f '' Icc a b) ∩ W).Nonempty := ⟨f t,⟨t,ht,rfl⟩,hw⟩
    obtain ⟨z,hz⟩ := hPre V W hV hW hUnion hHitV hHitW
    exact False.elim ((disjoint_left.mp hDis) hz.2.1 hz.2.2)

end
end EMClassification
#print axioms EMClassification.original_actual_labeled_side_persists_along_continuous_stationary_arc