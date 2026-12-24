import TOD6_HORIZON_MOSER_SOBOLEV_NORM_STEP
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open Set Filter Function MeasureTheory
open scoped ENNReal
namespace EMClassification
noncomputable section

theorem horizon_sobolev_eLp_to_same_integral_moments
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → ℝ) (D : X → E) (C : NNReal)
    (hf : AEStronglyMeasurable f μ) (hD : MemLp D 2 μ)
    (hSob : eLpNorm f 6 μ ≤ (C:ℝ≥0∞)*eLpNorm D 2 μ) :
    (∫ x, f x^6 ∂μ) ^ (1/6 : ℝ) ≤ (C:ℝ)*(∫ x, ‖D x‖^2 ∂μ) ^ (1/2 : ℝ) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hD.eLpNorm_ne_top) hSob
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm,toReal_eLpNorm] at h
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hD.aestronglyMeasurable] at h
  have h6 (x : X) : ‖f x‖ ^ (6:ℝ) = f x^6 := by
    rw [Real.norm_eq_abs,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    change |f x|^(2*3:ℕ) = f x^(2*3:ℕ)
    rw [pow_mul,pow_mul,sq_abs]
  have h2 (x : X) : ‖D x‖ ^ (2:ℝ) = ‖D x‖^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num only [ENNReal.toReal_ofNat,one_div] at h ⊢
  simpa only [h6,h2] using h

end
end EMClassification
#print axioms EMClassification.horizon_sobolev_eLp_to_same_integral_moments