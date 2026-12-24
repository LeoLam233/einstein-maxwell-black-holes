import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open Set MeasureTheory
namespace EMClassification
noncomputable section

theorem horizon_generator_scalar_screen_integral_Cauchy
    (v : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hv₂ : IntervalIntegrable (fun t => (v t)^2) volume a b) :
    (∫ t in a..b,v t)^2 ≤ (b-a)*(∫ t in a..b,(v t)^2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let J := ∫ t in a..b,v t
  let L := b-a
  let m := J/L
  have hL : 0 < L := sub_pos.mpr hlt
  have hm : m*L = J := div_mul_cancel₀ _ hL.ne'
  have hSquare : (fun t => (v t-m)^2) =
      (fun t => ((v t)^2-(2*m)*v t)+m^2) := by
    funext t
    ring
  have hnn : 0 ≤ ∫ t in a..b,(v t-m)^2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  rw [hSquare,
    intervalIntegral.integral_add (hv₂.sub (hv.const_mul (2*m))) intervalIntegrable_const,
    intervalIntegral.integral_sub hv₂ (hv.const_mul (2*m)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hnn
  change 0 ≤ (∫ t in a..b,(v t)^2) - (2*m)*J + L*m^2 at hnn
  have hh := mul_nonneg hL.le hnn
  change J^2 ≤ L*(∫ t in a..b,(v t)^2)
  calc
    J^2 = (m*L)^2 := by rw [hm]
    _ ≤ L*(∫ t in a..b,(v t)^2) := by
      rw [← hm] at hh
      nlinarith only [hh]

end
end EMClassification
#print axioms EMClassification.horizon_generator_scalar_screen_integral_Cauchy
