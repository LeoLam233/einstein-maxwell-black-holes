import TOD6_HORIZON_PARAMETER_WEIGHT_CONTINUOUS

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A finite closed parameter rectangle with prescribed upper scale,
and simultaneous validity of the original horizon germs. -/
theorem horizon_parameter_rectangle_below (Q : SpaceModel → Prop)
    (hQ : ∀ᶠ x in 𝓝 (0 : SpaceModel), Q x) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, ∀ t ∈ Icc (-r) r, ∀ y ∈ closedBall (0 : LabelPlane) r,
      Q (rayParameterFrame (t,y)) := by
  obtain ⟨s,hs,hS⟩ := horizon_parameter_closed_rectangle_of_germ Q hQ
  let r := (min s R)/2
  have hr : 0 < r := half_pos (lt_min hs hR)
  have hrs : r ≤ s := (half_le_self (lt_min hs hR).le).trans (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hs hR)).trans_le (min_le_right _ _)
  exact ⟨r,⟨hr,hrR⟩,fun t ht y hy => hS t (Icc_subset_Icc (neg_le_neg hrs) hrs ht) y
    (closedBall_subset_closedBall hrs hy)⟩

end
end EMClassification
#print axioms EMClassification.horizon_parameter_rectangle_below