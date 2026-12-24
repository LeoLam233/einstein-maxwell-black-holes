import CLASSIFICATION_TARGET_G_R2

/- Differentiation uses precisely the shift and angular denominator in the published
target. Its field-independent charge parameter is the sum of the two squares. -/
namespace EMClassification.KNParameters
noncomputable section
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

def angularDenomRadialDerivative (p : KNParameters) (r θ : ℝ) : ℝ :=
  4*r*(r^2+p.spin^2)-p.spin^2*(2*r-2*p.mass)*(Real.sin θ)^2

theorem actual_angularDenom_has_radial_derivative (p : KNParameters) (r θ : ℝ) :
    HasDerivAt (fun x => p.angularDenom x θ) (p.angularDenomRadialDerivative r θ) r := by
  have r2 : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have mr : HasDerivAt (fun x : ℝ => 2*p.mass*x) (2*p.mass) r := by
    simpa using (hasDerivAt_id r).const_mul (2*p.mass)
  have hd : HasDerivAt p.delta (2*r-2*p.mass) r :=
    ((r2.add_const (p.spin^2)).sub mr).add_const p.qsq
  have A := ((r2.add_const (p.spin^2)).pow 2).sub
    ((hd.const_mul (p.spin^2)).mul_const ((Real.sin θ)^2))
  change HasDerivAt (fun x:ℝ=>(x^2+p.spin^2)^2-p.spin^2*p.delta x*(Real.sin θ)^2) _ r
  exact A.congr_deriv (by unfold angularDenomRadialDerivative; ring)

theorem actual_axialShift_radial_derivative (p : KNParameters) {r θ : ℝ} (hr : p.outerRadius < r) :
    deriv (fun x => p.axialShift x θ) r =
      p.spin*((2*p.mass*r-p.qsq)*p.angularDenomRadialDerivative r θ -
        2*p.mass*p.angularDenom r θ)/(p.angularDenom r θ)^2 := by
  have mr : HasDerivAt (fun x : ℝ => 2*p.mass*x) (2*p.mass) r := by
    simpa using (hasDerivAt_id r).const_mul (2*p.mass)
  have h := (((mr.sub_const p.qsq).const_mul (-p.spin)).div
    (actual_angularDenom_has_radial_derivative p r θ) (p.angularDenom_pos hr θ).ne').deriv
  change deriv (fun x : ℝ => (-p.spin*(2*p.mass*x-p.qsq))/p.angularDenom x θ) r = _
  exact h.trans (by ring)

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.actual_angularDenom_has_radial_derivative
#print axioms EMClassification.KNParameters.actual_axialShift_radial_derivative
