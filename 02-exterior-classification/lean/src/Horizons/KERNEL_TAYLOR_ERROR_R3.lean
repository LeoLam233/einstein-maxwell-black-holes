import TOD6_HORIZON_MOLLIFY_FDERIV_R4

open Set MeasureTheory Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Recenter the derivative-of-kernel expression at the Taylor jet.
The constant and linear moments are used as exact equalities. -/
theorem horizon_kernel_taylor_identity
    (μ : Measure E) (f D : E → ℝ) (L : E →L[ℝ] ℝ)
    (x v : E) {r : ℝ} (hr : r ≠ 0)
    (hF : Integrable (fun z => f (x-r • z)*D z) μ)
    (hD : Integrable D μ) (hL : Integrable (fun z => L z * D z) μ)
    (hD₀ : (∫ z, D z ∂μ) = 0) (hMom : (∫ z, L z * D z ∂μ) = -L v) :
    (∫ z, f (x-r • z)*D z ∂μ) / r - L v =
      (∫ z, (f (x-r • z)-f x+r*L z)*D z ∂μ) / r := by
  have hD' : Integrable (fun z => f x * D z) μ := hD.const_mul _
  have hL' : Integrable (fun z => r * (L z * D z)) μ := hL.const_mul _
  have hEq : (fun z => (f (x-r • z)-f x+r*L z)*D z) =
    (fun z => (f (x-r • z)*D z-f x*D z) + r*(L z*D z)) := by
    funext z
    ring
  have hSub : Integrable (fun z => f (x-r • z)*D z-f x*D z) μ := hF.sub hD'
  rw [hEq,integral_add hSub hL',integral_sub hF hD']
  simp only [integral_const_mul,hD₀,hMom,mul_zero,sub_zero]
  field_simp; ring

omit [NormedSpace ℝ E] in
/-- Pointwise Taylor control on the kernel support gives the proper
derivative error bound, with no translated gradient as an input. -/
theorem horizon_kernel_taylor_error
    (μ : Measure E) (R D : E → ℝ)
    {r η : ℝ} (hr : 0 < r)
    (hR : Integrable (fun z => R z*D z) μ)
    (hW : Integrable (fun z => ‖z‖*|D z|) μ)
    (hTaylor : ∀ z, D z ≠ 0 → |R z| ≤ η*r*‖z‖) :
    |(∫ z, R z*D z ∂μ) / r| ≤ η*(∫ z, ‖z‖*|D z| ∂μ) := by
  rw [abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).2
  have hPt (z : E) : |R z*D z| ≤ (η*r)*(‖z‖*|D z|) := by
    by_cases hz : D z = 0
    · simp [hz]
    · rw [abs_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hTaylor z hz) (abs_nonneg _)
  calc
    |∫ z, R z*D z ∂μ| ≤ ∫ z, |R z*D z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (η*r)*(‖z‖*|D z|) ∂μ :=
      integral_mono hR.abs (hW.const_mul _) hPt
    _ = _ := by rw [integral_const_mul]; ring

end
end EMClassification
#print axioms EMClassification.horizon_kernel_taylor_identity
#print axioms EMClassification.horizon_kernel_taylor_error
