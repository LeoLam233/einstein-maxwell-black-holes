import TOD6_HORIZON_FRACTION_POINCARE_R4
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The final measure-theoretic passage in Moser's iteration.
A uniform bound on powers with unbounded integer exponent is
an essential bound, with no monotonicity of the exponents needed. -/
theorem horizon_ess_bound_of_unbounded_moments
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (h0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    {B a : ℝ} (hB : 0 < B) (ha : B < a)
    (hInt : ∀ n, Integrable (fun x => f x ^ p n) μ)
    (hMom : ∀ n, (∫ x, f x ^ p n ∂μ) ≤ B ^ p n) :
    μ {x | a ≤ f x} = 0 := by
  let U := {x | a ≤ f x}
  have hU : MeasurableSet U := hf measurableSet_Ici
  by_contra hn
  have hc : 0 < (μ U).toReal := ENNReal.toReal_pos hn (measure_ne_top μ U)
  have hLower (n : ℕ) :
      (μ U).toReal*a^p n ≤ ∫ x, f x ^ p n ∂μ := by
    have hPow : ∀ᵐ x ∂(μ.restrict U), a ^ p n ≤ f x ^ p n := by
      filter_upwards [ae_restrict_mem hU] with x hx
      exact pow_le_pow_left₀ (hB.trans ha).le hx _
    have hI := integral_mono_ae (integrable_const _) ((hInt n).restrict) hPow
    rw [setIntegral_const,smul_eq_mul] at hI
    exact hI.trans (setIntegral_le_integral (hInt n) (h0.mono fun _ h => pow_nonneg h _))
  let r := a/B
  have hr : 1 < r := (lt_div_iff₀ hB).2 (by simpa only [one_mul] using ha)
  have hPow (n : ℕ) : 1 + (n:ℝ)*(r-1) ≤ r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ r)
      rw [← pow_succ] at h
      push_cast
      nlinarith only [h,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (r-1))]
  have hCap (n : ℕ) : (μ U).toReal * r^(p n) ≤ 1 := by
    dsimp [r]
    rw [div_pow,← mul_div_assoc,div_le_one (pow_pos hB _)]
    exact (hLower n).trans (hMom n)
  obtain ⟨k,hk⟩ := exists_nat_gt ((μ U).toReal⁻¹/(r-1))
  obtain ⟨n,hnk⟩ := (tendsto_atTop.mp hp k).exists
  have hkn : (k:ℝ) ≤ p n := by exact_mod_cast hnk
  have ht := mul_lt_mul_of_pos_right (hk.trans_le hkn) (sub_pos.mpr hr)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at ht
  have ht' := mul_lt_mul_of_pos_left ht hc
  rw [mul_inv_cancel₀ hc.ne'] at ht'
  have hfin := mul_le_mul_of_nonneg_left (hPow (p n)) hc.le
  nlinarith only [ht',hfin,hCap n,hc]

end
end EMClassification
#print axioms EMClassification.horizon_ess_bound_of_unbounded_moments

