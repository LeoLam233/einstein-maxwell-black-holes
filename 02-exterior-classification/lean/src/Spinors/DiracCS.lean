import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! C30R L4970–4979 and L5041–5046. Real integrated Cauchy–Schwarz,
valid also when either quadratic integral is zero and for any restricted
or weighted measure. -/
namespace EMClassification.Tod3.SpinEnd

open MeasureTheory Filter
noncomputable section

theorem weighted_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (fm : AEStronglyMeasurable f μ) (gm : AEStronglyMeasurable g μ)
    (f₂ : Integrable (fun x => f x ^ 2) μ) (g₂ : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  have Iprod : Integrable (fun x => f x * g x) μ := by
    have Imaj : Integrable (fun x => (f x^2 + g x^2)/2) μ := (f₂.add g₂).div_const 2
    refine Imaj.mono' (fm.mul gm) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h := sq_nonneg (|f x| - |g x|)
    rw [sub_sq, sq_abs, sq_abs] at h
    nlinarith only [h]
  refine ⟨Iprod,?_⟩
  let a := ∫ x, f x^2 ∂μ
  let b := ∫ x, g x^2 ∂μ
  let c := ∫ x, f x*g x ∂μ
  have an : 0 ≤ a := integral_nonneg fun x => sq_nonneg (f x)
  have q (t : ℝ) : 0 ≤ t^2*a - 2*t*c + b := by
    have P : (fun x => (t * f x - g x)^2) =
        fun x => (t^2*f x^2 - (2*t)*(f x*g x)) + g x^2 := by
      funext x
      ring
    have mono : 0 ≤ ∫ x, (t*f x-g x)^2 ∂μ := integral_nonneg fun x => sq_nonneg (t*f x-g x)
    have kF : Integrable (fun x => t^2*f x^2) μ := f₂.const_mul (t^2)
    have kI : Integrable (fun x => (2*t)*(f x*g x)) μ := Iprod.const_mul (2*t)
    have kS : Integrable (fun x => t^2*f x^2 - (2*t)*(f x*g x)) μ := kF.sub kI
    rw [P, integral_add kS g₂, integral_sub kF kI,
      integral_const_mul, integral_const_mul] at mono
    exact mono
  change c^2 ≤ a*b
  rcases an.eq_or_lt with az | ap
  · have cz : c = 0 := by
      by_contra cn
      have z := q ((b+1)/(2*c))
      have e : 2*((b+1)/(2*c))*c = b+1 := by field_simp
      rw [←az, mul_zero, zero_sub, e] at z
      linarith only [z]
    rw [←az, cz]
    norm_num
  · have z := q (c/a)
    have eq : (c/a)^2*a - 2*(c/a)*c + b = b-c^2/a := by
      field_simp
      ring
    rw [eq] at z
    have h : c^2/a ≤ b := sub_nonneg.mp z
    simpa [mul_comm] using (div_le_iff₀ ap).mp h

#print axioms weighted_cauchy_schwarz

end
end EMClassification.Tod3.SpinEnd
