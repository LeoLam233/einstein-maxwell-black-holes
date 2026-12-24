import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MODEL_FOUNDATION_R3

/-! The integrand for the compact-tube time is a nonnegative
weighted family of covectors in one actual time-oriented
Lorentz frame. The resulting covector remains strictly inside
the same cone when the weight has positive total mass. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem actualStationary_average_strict_physical_temporal_cone
    (μ : Measure X) (w a : X→ℝ) (v : X→E) (δ : ℝ) (D : 0<δ)
    (W : Integrable w μ) (A : Integrable (fun x=>w x*a x) μ)
    (V : Integrable (fun x=>w x • v x) μ)
    (P : ∀ᵐ x ∂μ,0≤w x ∧ ‖v x‖+δ≤a x)
    (pos : 0<(∫ x,w x ∂μ)) :
    ‖∫ x,w x • v x ∂μ‖ < ∫ x,w x*a x ∂μ := by
  have Q : Integrable (fun x=>δ*w x) μ := W.const_mul δ
  have C : ∫ x,‖w x • v x‖ ∂μ ≤ ∫ x,w x*a x-δ*w x ∂μ := by
    apply integral_mono_ae V.norm (A.sub Q)
    filter_upwards [P] with x H
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg H.1]
    have E := mul_le_mul_of_nonneg_left H.2 H.1
    rw [mul_add] at E
    change w x*‖v x‖≤w x*a x-δ*w x
    rw [mul_comm δ (w x)]
    exact le_sub_iff_add_le.mpr E
  calc
    _ ≤ ∫ x,‖w x • v x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x,w x*a x-δ*w x ∂μ := C
    _ = (∫ x,w x*a x ∂μ)-δ*(∫ x,w x ∂μ) := by
      rw [integral_sub A Q,integral_const_mul]
    _ < _ := sub_lt_self _ (mul_pos D pos)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationary_average_strict_physical_temporal_cone
