import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import NULL_AREA_GRADIENT_READ

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- The covariant derivative of a genuine written gradient is
symmetric in its two tested directions, using the actual torsion-free
connection and no field equation. -/
theorem chartGradient_covariant_symmetric {G : Cov2} {x : SpaceTimeModel}
    (h : MetricConnectionAt G x) {φ : SpaceTimeModel → ℝ}
    (hφ : ContDiffAt ℝ (1+1) φ x) {K : SpaceTimeModel → SpaceTimeModel}
    (hK : DifferentiableAt ℝ K x)
    (hGrad : ∀ᶠ y in 𝓝 x, ∀ w, chartB G y (K y) w = fderiv ℝ φ y w)
    (v w : SpaceTimeModel) :
    chartB G x (fderiv ℝ K x v + chartGamma G x v (K x)) w =
      chartB G x (fderiv ℝ K x w + chartGamma G x w (K x)) v := by
  have hjet (v w : SpaceTimeModel) :
      chartB G x (fderiv ℝ K x v + chartGamma G x v (K x)) w +
        chartB G x (K x) (chartGamma G x v w) =
      fderiv ℝ (fderiv ℝ φ) x v w := by
    let r := fun t : ℝ => x+t • v
    have h0 : r 0 = x := by simp [r]
    have hr : HasDerivAt r v 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have hKv := hK.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
    have hP := h.pair_deriv hr h0 hKv (hasDerivAt_const 0 w)
    simp only [Function.comp_apply,h0,zero_add] at hP
    have hf := hφ.fderiv_right_succ.differentiableAt (by decide)
    have hJ := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm).clm_apply (hasDerivAt_const 0 w)
    simp only [map_zero,add_zero] at hJ
    apply HasDerivAt.unique _ hJ
    apply hP.congr_of_eventuallyEq
    have hN : ∀ᶠ t in 𝓝 0, ∀ u, chartB G (r t) (K (r t)) u = fderiv ℝ φ (r t) u :=
      hr.continuousAt.eventually (h0.symm ▸ hGrad)
    exact hN.mono fun t ht => (ht w).symm
  have h₁ := hjet v w
  have h₂ := hjet w v
  rw [h.torsion w v] at h₂
  rw [hφ.isSymmSndFDerivAt (by simp;decide) w v] at h₂
  linarith only [h₁,h₂]

end EMClassification
#print axioms EMClassification.chartGradient_covariant_symmetric
