import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_AUTONOMOUS_FIELD_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The original written screen transport is linear in the frame
vector. This is its actual continuous-linear operator, not a new
choice of covariant connection. -/
def horizonGeneratorFrameLinear (G : Cov2)
    (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (x : SpaceTimeModel) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  let J := chartGamma G x (L x)
  let D := fderiv ℝ lam x (L x) - (lam x).comp J
  show SpaceTimeModel →L[ℝ] SpaceTimeModel from
    -(ContinuousLinearMap.smulRightL ℝ SpaceTimeModel SpaceTimeModel D (L x)) - J

theorem horizon_generator_frame_linear_reads
    (G : Cov2) (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (x E : SpaceTimeModel) :
    horizonGeneratorFrameLinear G L lam x E = horizonGeneratorFrameVelocity G L lam x E := by
  change -( (fderiv ℝ lam x (L x) - (lam x).comp (chartGamma G x (L x))) E • L x) -
    chartGamma G x (L x) E = _
  simp only [horizonGeneratorFrameVelocity,horizonGeneratorCovectorDerivative,
    sub_apply,ContinuousLinearMap.comp_apply,neg_smul]

theorem horizon_generator_frame_linear_continuousOn
    (G : Cov2) (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ) (U : Set SpaceTimeModel)
    (hΓ : ContinuousOn (chartGamma G) U) (hL : ContinuousOn L U)
    (hl : ContinuousOn lam U) (hdl : ContinuousOn (fderiv ℝ lam) U) :
    ContinuousOn (horizonGeneratorFrameLinear G L lam) U := by
  have hJ := hΓ.clm_apply hL
  have hD := (hdl.clm_apply hL).sub (hl.clm_comp hJ)
  let P := ContinuousLinearMap.smulRightL ℝ SpaceTimeModel SpaceTimeModel
  have hp : ContinuousOn (fun _ : SpaceTimeModel => P) U := continuousOn_const
  exact (((hp.clm_apply hD).clm_apply hL).neg).sub hJ

end
end EMClassification
#print axioms EMClassification.horizon_generator_frame_linear_reads
#print axioms EMClassification.horizon_generator_frame_linear_continuousOn
