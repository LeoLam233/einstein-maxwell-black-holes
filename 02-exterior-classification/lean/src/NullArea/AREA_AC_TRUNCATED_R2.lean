import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

namespace EMClassification.AreaRecurrence
open Set MeasureTheory

/-- Exact finite-ray integration by parts for the Lipschitz absolute
area factor. No differentiability at a zero of area is imposed. -/
theorem truncated_ac_area_variation
    {r : ℝ} (hr : 0 ≤ r) (A φ : ℝ → ℝ)
    (hA : AbsolutelyContinuousOnInterval A 0 r)
    (hφ : AbsolutelyContinuousOnInterval φ 0 r)
    (hDint : IntervalIntegrable (deriv A) volume 0 r)
    (hprod : IntervalIntegrable (fun t => deriv A t * φ t) volume 0 r)
    (initial : φ 0 = 0) (ar : 0 ≤ A r)
    (bounds : ∀ t ∈ Icc 0 r, 0 ≤ φ t ∧ φ t ≤ 1)
    (monotone_sign : ∀ t ∈ Icc 0 r, deriv A t ≤ 0) :
    0 ≤ (∫ t in 0..r, A t * deriv φ t) ∧ (∫ t in 0..r, A t * deriv φ t) ≤ A 0 := by
  have ibp := hA.integral_mul_deriv_eq_deriv_mul hφ
  have ftc := hA.integral_deriv_eq_sub
  have upper : (∫ t in 0..r, deriv A t * φ t) ≤ 0 := by
    have hu := intervalIntegral.integral_mono_on hr hprod
      (intervalIntegrable_const (c:=(0:ℝ))) (fun t ht =>
        mul_nonpos_of_nonpos_of_nonneg (monotone_sign t ht) (bounds t ht).1)
    simpa only [intervalIntegral.integral_zero] using hu
  have lower : (∫ t in 0..r, deriv A t) ≤ ∫ t in 0..r, deriv A t * φ t :=
    intervalIntegral.integral_mono_on hr hDint hprod (fun t ht => by
      simpa using mul_le_mul_of_nonpos_left (bounds t ht).2 (monotone_sign t ht))
  have b : A r * φ r ≤ A r := by
    simpa using mul_le_mul_of_nonneg_left (bounds r ⟨hr,le_rfl⟩).2 ar
  have p : 0 ≤ A r * φ r := mul_nonneg ar (bounds r ⟨hr,le_rfl⟩).1
  rw [initial,mul_zero,sub_zero] at ibp
  exact ⟨by linarith only [ibp,upper,p],by linarith only [ibp,ftc,lower,b]⟩

/-- The horizontal primitive of the compactly supported weighted
vector field has no end contribution when integrating its line
derivative. Lipschitz regularity suffices. -/
theorem flux_line_derivative_zero {l r : ℝ} {F : ℝ → ℝ} {K : NNReal}
    (hF : LipschitzOnWith K F (uIcc l r)) (hl : F l = 0) (hr : F r = 0) :
    (∫ t in l..r, deriv F t) = 0 := by
  rw [hF.absolutelyContinuousOnInterval.integral_deriv_eq_sub,hl,hr,sub_zero]

end EMClassification.AreaRecurrence

#print axioms EMClassification.AreaRecurrence.truncated_ac_area_variation
#print axioms EMClassification.AreaRecurrence.flux_line_derivative_zero
