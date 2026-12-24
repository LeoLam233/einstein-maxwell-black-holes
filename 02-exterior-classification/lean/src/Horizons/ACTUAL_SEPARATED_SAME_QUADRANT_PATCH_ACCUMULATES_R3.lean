import TOD6_HORIZON_ACTUAL_SEPARATED_SAME_QUADRANT_PATCH_CONNECTED

open Set Filter Metric
open scoped Topology
namespace EMClassification
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in theorem original_corner_positive_quadrant_approaches_closed_point
    (z : Y × (ℝ × ℝ)) (hz1 : 0 ≤ z.2.1) (hz2 : 0 ≤ z.2.2)
    {r : ℝ} (hr : 0 < r) :
    z ∈ closure (ball z r ∩ originalCornerPositiveQuadrant) := by
  let c : ℝ → Y × (ℝ × ℝ) := fun t => (z.1,(z.2.1+t,z.2.2+t))
  have hc : ContinuousAt c 0 := continuousAt_const.prodMk
    ((continuousAt_const.add continuousAt_id).prodMk (continuousAt_const.add continuousAt_id))
  have hc0 : c 0 = z := by simp [c]
  have ht : Tendsto c (𝓝[>] (0:ℝ)) (𝓝 z) := by
    rw [← hc0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hball := ht.eventually (ball_mem_nhds z hr)
  apply mem_closure_of_tendsto ht
  filter_upwards [hball,self_mem_nhdsWithin] with t hb ht'
  exact ⟨hb,add_pos_of_nonneg_of_pos hz1 ht',add_pos_of_nonneg_of_pos hz2 ht'⟩

omit [NormedSpace ℝ Y] in theorem original_corner_same_quadrant_patch_accumulates
    {X : Type*} [TopologicalSpace X] (E : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (z : Y × (ℝ × ℝ)) (hz1 : 0 ≤ z.2.1) (hz2 : 0 ≤ z.2.2)
    {r : ℝ} (hr : 0 < r) (hR : ball z r ⊆ E.target) :
    E.symm z ∈ closure (E.symm '' (ball z r ∩ originalCornerPositiveQuadrant)) := by
  have hz : z ∈ E.target := hR (mem_ball_self hr)
  have hcl := original_corner_positive_quadrant_approaches_closed_point z hz1 hz2 hr
  let W := ball z r ∩ originalCornerPositiveQuadrant
  have hWithin : ContinuousWithinAt E.symm W z :=
    ((E.symm.continuousOn z hz).continuousAt (E.open_target.mem_nhds hz)).continuousWithinAt
  have : NeBot (𝓝[W] z) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact mem_closure_of_tendsto hWithin
    (Filter.Eventually.mono (show ∀ᶠ x in 𝓝[W] z, x ∈ W from self_mem_nhdsWithin) (fun x hx => ⟨x,hx,rfl⟩))

end EMClassification
#print axioms EMClassification.original_corner_positive_quadrant_approaches_closed_point
#print axioms EMClassification.original_corner_same_quadrant_patch_accumulates
