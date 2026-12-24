import TOD6_HORIZON_ACTUAL_AUX_DIRECTIONAL_JET_SCALAR_SMOOTH_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonNullNormalizedField (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (q : GeodesicState) : GeodesicState :=
  (q.2,horizonNullAuxiliarySpeedCorrection G A q.1 q.2 • q.2 -
    chartGamma G q.1 q.2 q.2)

/-- Smoothness of the real normalized phase field from scalar
coordinate derivatives of the same auxiliary two-tensor. -/
theorem horizon_null_normalized_field_smooth_at
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear) (q : GeodesicState)
    (hΓ : ContDiffAt ℝ ∞ (chartGamma G) q.1)
    (hA : ContDiffAt ℝ ∞ A q.1)
    (hNear : ∀ᶠ x in 𝓝 q.1, DifferentiableAt ℝ A x)
    (hPos : 0 < A q.1 q.2 q.2) :
    ContDiffAt ℝ ∞ (horizonNullNormalizedField G A) q := by
  have hAx := hA.comp q contDiffAt_fst
  have hV : ContDiffAt ℝ ∞ (fun p : GeodesicState => p.2) q := contDiffAt_snd
  have hΓx := hΓ.comp q contDiffAt_fst
  have hAcc := (hΓx.clm_apply hV).clm_apply hV
  have h1 := (hAx.clm_apply hAcc).clm_apply hV
  have h2 : ContDiffAt ℝ ∞ (fun p : GeodesicState => fderiv ℝ A p.1 p.2 p.2 p.2) q :=
    horizon_auxiliary_directional_jet_smooth_from_scalar A q hNear
      (fun i j => ((hA.clm_apply (contDiffAt_const (c:=eAxis i))).clm_apply (contDiffAt_const (c:=eAxis j))))
  have h3 := (hAx.clm_apply hV).clm_apply hV
  have hCorr : ContDiffAt ℝ ∞
      (fun p : GeodesicState => horizonNullAuxiliarySpeedCorrection G A p.1 p.2) q := by
    exact (h1.sub (h2.div_const 2)).div h3 hPos.ne'
  exact hV.prodMk ((hCorr.smul hV).sub hAcc)

end
end EMClassification
#print axioms EMClassification.horizon_null_normalized_field_smooth_at
