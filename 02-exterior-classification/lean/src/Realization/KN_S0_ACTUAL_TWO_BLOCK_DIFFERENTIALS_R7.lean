import TOD2_REALIZATION_KN_S0_ACTUAL_TWO_METRIC_RICCI_BLOCK_R4
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
theorem kn_sZero_two_block_varying_metric_derivative
    (ε z:ℝ) (f f₁:ℝ→ℝ) (df:HasDerivAt f (f₁ z) z) (f0:f z≠0)
    (i j:KIx2) :
    HasDerivAt (fun t=>knTwoBlockMetric ε (f t) i j)
      (knTwoBlockMetricFirst ε (f z) (f₁ z) 1 i j) z := by
  have h₀ : HasDerivAt (fun t:ℝ=>ε*f t) (ε*f₁ z) z := df.const_mul ε
  have h₁ : HasDerivAt (fun t:ℝ=>1/f t) (-(f₁ z)/(f z)^2) z := by
    have d : HasDerivAt (f⁻¹) (-(f₁ z)/(f z)^2) z := HasDerivAt.inv df f0
    simp only [one_div]
    exact d
  fin_cases i <;> fin_cases j
  · simpa [knTwoBlockMetric,knTwoBlockMetricFirst] using h₀
  · simpa [knTwoBlockMetric,knTwoBlockMetricFirst] using hasDerivAt_const z (0:ℝ)
  · simpa [knTwoBlockMetric,knTwoBlockMetricFirst] using hasDerivAt_const z (0:ℝ)
  · change HasDerivAt (fun t:ℝ=>1/f t) (-(f₁ z)/(f z)^2) z
    exact h₁

theorem kn_sZero_two_block_varying_connection_derivative
    (ε z:ℝ) (f f₁:ℝ→ℝ) (f₂:ℝ)
    (df:HasDerivAt f (f₁ z) z) (ddf:HasDerivAt f₁ f₂ z) (f0:f z≠0)
    (k i j:KIx2) :
    HasDerivAt (fun t=>knTwoBlockChristoffel ε (f t) (f₁ t) k i j)
      (knTwoBlockChristoffelFirst ε (f z) (f₁ z) f₂ 1 k i j) z := by
  have denom : 2*f z≠0 := mul_ne_zero (by norm_num) f0
  have F : HasDerivAt (fun t:ℝ=>f₁ t/(2*f t)) ((f₂*f z-(f₁ z)^2)/(2*(f z)^2)) z := by
    have g : HasDerivAt (fun t:ℝ=>2*f t) (2*f₁ z) z := df.const_mul 2
    have a := HasDerivAt.div ddf g denom
    apply a.congr_deriv
    field_simp [f0]
  have Fneg : HasDerivAt (fun t:ℝ=> -(f₁ t)/(2*f t)) (-(f₂*f z-(f₁ z)^2)/(2*(f z)^2)) z := by
    convert HasDerivAt.neg F using 1
    · funext t
      rw [neg_div]
      rfl
    · rw [neg_div]
  have T : HasDerivAt (fun t:ℝ=> -(ε*f t*f₁ t)/2) (-ε*((f₁ z)^2+f z*f₂)/2) z := by
    have q : HasDerivAt (fun t:ℝ=>f t*f₁ t) (f₁ z*f₁ z+f z*f₂) z := HasDerivAt.mul df ddf
    have p := q.const_mul (-ε/2)
    convert p using 1
    · funext t
      ring
    · ring
  have Fneg' : HasDerivAt (fun t:ℝ=> -(f₁ t)/(2*f t)) (((f₁ z)^2-f₂*f z)/(2*(f z)^2)) z := by
    apply Fneg.congr_deriv
    ring
  have T' : HasDerivAt (fun t:ℝ=> -(ε*f t*f₁ t)/2) (-(ε*((f₁ z)^2+f z*f₂))/2) z := by
    apply T.congr_deriv
    ring
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [knTwoBlockChristoffel,knTwoBlockChristoffelFirst] <;>
    first | exact F | exact Fneg' | exact T' | exact hasDerivAt_const z (0:ℝ)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_two_block_varying_metric_derivative
#print axioms EMClassification.KNConverse.kn_sZero_two_block_varying_connection_derivative
