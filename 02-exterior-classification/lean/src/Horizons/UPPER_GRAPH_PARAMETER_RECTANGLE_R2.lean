import TOD6_HORIZON_ACTUAL_SUPPORT_GRAPH_R2
import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_BEAM_REGULAR_BOREL

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The derivative of one chosen actual spatial projection is
nondegenerate throughout a smaller parameter germ. -/
theorem horizon_upper_graph_det_nonzero_near
    (W : SpaceModel → SpaceTimeModel)
    (hW : ContDiffAt ℝ (1+1) W 0)
    (hI : Injective (fderiv ℝ (nullAreaGraphProjection ∘ W) 0)) :
    ∀ᶠ y : SpaceModel in 𝓝 0,
      (fderiv ℝ (nullAreaGraphProjection ∘ W) y).det ≠ 0 := by
  let F := nullAreaGraphProjection ∘ W
  have hF : ContDiffAt ℝ (1+1) F 0 := nullAreaGraphProjection.contDiff.contDiffAt.comp 0 hW
  have hC : ContinuousAt (fun y => (fderiv ℝ F y).det) 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hF.fderiv_right_succ.continuousAt
  have hN : (fderiv ℝ F 0).det ≠ 0 := by
    change (fderiv ℝ F 0).toLinearMap.det ≠ 0
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr hI)
  exact hC.tendsto.eventually (isClosed_singleton.isOpen_compl.mem_nhds hN)

/-- Every property on the common near-center parameter domain holds
on a genuine closed product box on the same generator/label split. -/
theorem horizon_parameter_closed_rectangle_of_germ (Q : SpaceModel → Prop)
    (hQ : ∀ᶠ x in 𝓝 (0 : SpaceModel), Q x) :
    ∃ r > 0, ∀ t ∈ Icc (-r) r, ∀ y ∈ closedBall (0 : LabelPlane) r,
      Q (rayParameterFrame (t,y)) := by
  have hNear : ∀ᶠ u : ℝ × LabelPlane in 𝓝 0, Q (rayParameterFrame u) := by
    have h : Tendsto (rayParameterFrame : (ℝ × LabelPlane) → SpaceModel) (𝓝 0) (𝓝 0) := by
      have ht := (rayParameterFrame.continuous.continuousAt (x:=(0 : ℝ × LabelPlane))).tendsto
      rwa [map_zero] at ht
    exact h.eventually hQ
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨R/2,by linarith,?_⟩
  intro t ht y hy
  apply hB
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  have hTimes : |t| ≤ R/2 := abs_le.mpr ht
  have hLabels : ‖y‖ ≤ R/2 := by simpa only [mem_closedBall,dist_zero_right] using hy
  exact (max_le hTimes hLabels).trans_lt (by linarith)

end
end EMClassification
#print axioms EMClassification.horizon_upper_graph_det_nonzero_near
#print axioms EMClassification.horizon_parameter_closed_rectangle_of_germ