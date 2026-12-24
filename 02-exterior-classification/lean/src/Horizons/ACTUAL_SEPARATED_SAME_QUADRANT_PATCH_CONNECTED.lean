import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_TWO_GAP_LOCAL_CHART_R2

open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def originalCornerPositiveQuadrant : Set (Y × (ℝ × ℝ)) :=
  {x | 0 < x.2.1 ∧ 0 < x.2.2}

theorem original_corner_positive_quadrant_convex :
    Convex ℝ (originalCornerPositiveQuadrant : Set (Y × (ℝ × ℝ))) := by
  intro x hx y hy a b ha hb hab
  change 0 < x.2.1 ∧ 0 < x.2.2 at hx
  change 0 < y.2.1 ∧ 0 < y.2.2 at hy
  have hab' : 0 < a ∨ 0 < b := by
    by_contra! hn
    linarith [hn.1,hn.2]
  change 0 < a*x.2.1+b*y.2.1 ∧ 0 < a*x.2.2+b*y.2.2
  rcases hab' with ha'|hb'
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le),
      add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)⟩
  · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg ha hx.1.le) (mul_pos hb' hy.1),
      add_pos_of_nonneg_of_pos (mul_nonneg ha hx.2.le) (mul_pos hb' hy.2)⟩

/-- Smaller same-quadrant chart windows have connected physical interiors.
The chart has not selected a different sheet or changed either defining gap. -/
theorem original_corner_same_quadrant_patch_preconnected
    {X : Type*} [TopologicalSpace X] (E : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (z : Y × (ℝ × ℝ)) (r : ℝ) (hr : ball z r ⊆ E.target) :
    IsPreconnected (E.symm '' (ball z r ∩ originalCornerPositiveQuadrant)) := by
  have hK : Convex ℝ (ball z r ∩ originalCornerPositiveQuadrant) :=
    (convex_ball z r).inter original_corner_positive_quadrant_convex
  exact hK.isPreconnected.image E.symm
    (E.symm.continuousOn.mono (fun _ hx => hr hx.1))

end
end EMClassification
#print axioms EMClassification.original_corner_positive_quadrant_convex
#print axioms EMClassification.original_corner_same_quadrant_patch_preconnected
