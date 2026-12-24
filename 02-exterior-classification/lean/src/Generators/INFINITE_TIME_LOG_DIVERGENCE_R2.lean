import TOD6_HORIZON_GENERATOR_RECIPROCAL_INFINITE_TIME_R2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
open scoped Interval
namespace EMClassification
noncomputable section

theorem horizon_generator_infinite_time_lower_integral
    (a b C u₀ : ℝ) (hab : a ≤ b) (hC : 0 < C) (hu : 0 < u₀) :
    (∫ t in a..b, u₀/(1+C*u₀*(t-a))) = Real.log (1+C*u₀*(b-a))/C := by
  let d := fun t : ℝ => 1+C*u₀*(t-a)
  let F := fun t : ℝ => Real.log (d t)/C
  have hd (t : ℝ) (ht : t ∈ Icc a b) : 0 < d t := by
    change 0 < 1+C*u₀*(t-a)
    have hta : 0 ≤ t-a := sub_nonneg.mpr ht.1
    positivity
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (u₀/d t) t := by
    have hdt : HasDerivAt d (C*u₀) t := by
      simpa only [id_eq,mul_one] using
        (((hasDerivAt_id t).sub_const a).const_mul (C*u₀)).const_add (1:ℝ)
    have hLog := ((Real.hasDerivAt_log (hd t ht).ne').comp t hdt).div_const C
    have hEq : (d t)⁻¹*(C*u₀)/C = u₀/d t := by field_simp
    rwa [hEq] at hLog
  have hI : IntervalIntegrable (fun t => u₀/d t) volume a b := by
    have hContD : Continuous d := continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))
    exact (continuousOn_const.div hContD.continuousOn (fun t ht => (hd t ht).ne')).intervalIntegrable_of_Icc hab
  have hFc : ContinuousOn F (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc
    (fun t ht => hf t (Ioo_subset_Icc_self ht)) hI
  simpa [F,d] using hFTC

theorem horizon_generator_infinite_time_integral_exceeds
    (a C u₀ M : ℝ) (hC : 0 < C) (hu : 0 < u₀) (hM : 0 ≤ M) :
    ∃ b ≥ a, M < ∫ t in a..b, u₀/(1+C*u₀*(t-a)) := by
  let b := a+(Real.exp (C*(M+1))-1)/(C*u₀)
  have hE : 1 ≤ Real.exp (C*(M+1)) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hab : a ≤ b := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hE) (by positivity))
  refine ⟨b,hab,?_⟩
  rw [horizon_generator_infinite_time_lower_integral a b C u₀ hab hC hu]
  have hd : 1+C*u₀*(b-a) = Real.exp (C*(M+1)) := by
    dsimp [b]
    field_simp
    ring
  rw [hd,Real.log_exp,mul_comm C, mul_div_cancel_right₀ _ hC.ne']
  linarith

end
end EMClassification
#print axioms EMClassification.horizon_generator_infinite_time_lower_integral
#print axioms EMClassification.horizon_generator_infinite_time_integral_exceeds
