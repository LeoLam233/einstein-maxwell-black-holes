import TOD6_HORIZON_ACTUAL_SEPARATED_SAME_QUADRANT_PATCH_ACCUMULATES_R3

open Set Filter Metric
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In one true label chart, every ambient neighborhood has a
smaller connected physical quadrant patch accumulating at the same
boundary point. Shrinking never changes the selected side. -/
theorem original_corner_same_quadrant_connected_neighborhood_shrink
    (E : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (z : Y × (ℝ × ℝ)) (hz : z ∈ E.target)
    (hz₁ : 0 ≤ z.2.1) (hz₂ : 0 ≤ z.2.2)
    (U : Set X) (hU : U ∈ 𝓝 (E.symm z)) :
    ∃ r > (0:ℝ), ball z r ⊆ E.target ∧
      let V := E.symm '' (ball z r ∩ originalCornerPositiveQuadrant)
      V ⊆ U ∧ IsPreconnected V ∧ E.symm z ∈ closure V := by
  have hCont : ContinuousAt E.symm z :=
    (E.symm.continuousOn z hz).continuousAt (E.open_target.mem_nhds hz)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (E.open_target.mem_nhds hz) (hCont.tendsto hU))
  have hT : ball z r ⊆ E.target := fun _ h => (hR h).1
  exact ⟨r,hr,hT,
    (by rintro _ ⟨x,hx,rfl⟩; exact (hR hx.1).2),
    original_corner_same_quadrant_patch_preconnected E z r hT,
    original_corner_same_quadrant_patch_accumulates E z hz₁ hz₂ hr hT⟩

end EMClassification
#print axioms EMClassification.original_corner_same_quadrant_connected_neighborhood_shrink
