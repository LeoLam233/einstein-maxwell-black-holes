import TOD6_HORIZON_GENERATOR_RECIPROCAL_FINITE_TIME_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
namespace EMClassification
noncomputable section

theorem horizon_generator_finite_time_screen_energy
    (u du v : ℝ → ℝ) (a b C c : ℝ) (hab : a ≤ b) (hC : 0 ≤ C) (hc : 0 < c)
    (hU : ∀ t ∈ Icc a b, 0 < u t)
    (hCap : ∀ t ∈ Icc a b, u t ≤ 2*u a)
    (hD : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (hDu : IntervalIntegrable du volume a b)
    (hV : IntervalIntegrable (fun t => (v t)^2) volume a b)
    (h : ∀ t ∈ Ioo a b, du t ≤ C*(u t)^2-c*(v t)^2) :
    (∫ t in a..b, (v t)^2) ≤ (u a+4*C*(u a)^2*(b-a))/c := by
  have hCont : ContinuousOn u (Icc a b) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hI : IntervalIntegrable (fun t => 4*C*(u a)^2-c*(v t)^2) volume a b :=
    intervalIntegrable_const.sub (hV.const_mul c)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hab hDu hI
    (fun t ht => (h t ht).trans (sub_le_sub_right
      (by
        have hSq := pow_le_pow_left₀ (hU t (Ioo_subset_Icc_self ht)).le
          (hCap t (Ioo_subset_Icc_self ht)) 2
        nlinarith only [mul_le_mul_of_nonneg_left hSq hC])
      _))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hCont
    (fun t ht => hD t (Ioo_subset_Icc_self ht)) hDu
  rw [hFTC,intervalIntegral.integral_sub intervalIntegrable_const (hV.const_mul c),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul] at hh
  apply (le_div_iff₀ hc).mpr
  nlinarith only [hh,(hU b (right_mem_Icc.mpr hab)).le]

end
end EMClassification
#print axioms EMClassification.horizon_generator_finite_time_screen_energy
