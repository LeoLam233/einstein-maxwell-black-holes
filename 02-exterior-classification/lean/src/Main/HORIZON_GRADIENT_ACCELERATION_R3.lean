import HORIZON_GRADIENT_HESSIAN_SYMMETRY_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

theorem chartGradient_covariant_acceleration {G : Cov2} {x : SpaceTimeModel}
    (h : MetricConnectionAt G x) {φ : SpaceTimeModel → ℝ}
    (hφ : ContDiffAt ℝ (1+1) φ x) {K : SpaceTimeModel → SpaceTimeModel}
    (hK : DifferentiableAt ℝ K x)
    (hGrad : ∀ᶠ y in 𝓝 x, ∀ w, chartB G y (K y) w = fderiv ℝ φ y w)
    (w : SpaceTimeModel) :
    2 * chartB G x (fderiv ℝ K x (K x) + chartGamma G x (K x) (K x)) w =
      fderiv ℝ (fun y => chartB G y (K y) (K y)) x w := by
  let r := fun t : ℝ => x+t • w
  have h0 : r 0 = x := by simp [r]
  have hr : HasDerivAt r w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hKw := hK.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
  have hA := h.pair_deriv hr h0 hKw hKw
  simp only [Function.comp_apply,h0] at hA
  let Q := fun y => chartB G y (K y) (K y)
  have hQ : DifferentiableAt ℝ Q x :=
    (((h.B.differentiableAt (by decide)).clm_apply hK).clm_apply hK)
  have hD := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
  have hm := hA.unique hD
  have hrw := chartGradient_covariant_symmetric h hφ hK hGrad (K x) w
  have hm' : 2 * chartB G x (fderiv ℝ K x w + chartGamma G x w (K x)) (K x) =
      fderiv ℝ Q x w := by
    rw [two_mul]
    rw [h.symm (K x) (fderiv ℝ K x w + chartGamma G x w (K x))] at hm
    exact hm
  exact congrArg (fun q : ℝ => 2*q) hrw |>.trans hm'

end EMClassification
#print axioms EMClassification.chartGradient_covariant_acceleration
