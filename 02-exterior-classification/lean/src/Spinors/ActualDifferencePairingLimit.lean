import integration_tod3.SpinActualDifferenceAdjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The difference quotient on a genuine compact smooth test has
a uniform scalar bound as the step tends to zero. Together with
the exact adjoint this converts the tested quotient limit to the
physical weak derivative, without pointwise assumptions on u. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chart_compact_test_direction_bound {φ : E→ℝ}
    (hφ : ContDiff ℝ ∞ φ) (S : HasCompactSupport φ) (v : E) :
    ∃ C : ℝ,0≤C ∧ ∀ x,|chartDirectional v φ x|≤C := by
  have c : Continuous (fun x=>chartDirectional v φ x) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (S.isCompact.image c.abs).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun x=>?_⟩
  by_cases h : x∈tsupport φ
  · exact (hC ⟨x,h,rfl⟩).trans (le_max_left _ _)
  · have z : chartDirectional v φ x=0 := by
      unfold chartDirectional
      rw [fderiv_of_notMem_tsupport ℝ h]
      rfl
    rw [z,abs_zero]
    exact le_max_right _ _

theorem chartDifference_real_average {φ : E→ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v x : E) (h : ℝ) (hn : h≠0) :
    actualChartDifference φ v h x=
      ∫ t in Ioc (0:ℝ) 1,chartDirectional v φ (x+t • (h • v)) := by
  let p : ℝ→E := fun t=>x+t • (h • v)
  let q : ℝ→ℝ := fun t=>chartDirectional v φ (p t)
  have U : Continuous q := ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have D (t : ℝ) : HasDerivAt (φ ∘ p) (h*q t) t := by
    have P : HasDerivAt p (h • v) t := by
      change HasDerivAt ((fun _ : ℝ=>x)+(fun s : ℝ=>id s • (h • v))) (h • v) t
      simpa only [zero_add,one_smul] using
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (h • v))
    have dd := ((hφ.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t P)
    simpa only [q,chartDirectional,map_smul,smul_eq_mul] using dd
  have W := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _=>D t) ((U.const_mul h).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_const_mul] at W
  simp only [p,Function.comp_apply,one_smul,zero_smul,add_zero] at W
  change (φ (x+h • v)-φ x)/h=_
  have R := (div_eq_iff hn).mpr (W.symm.trans (mul_comm _ _))
  exact R

theorem chartDifference_real_uniform {φ : E→ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v : E) (C : ℝ) (b : ∀ x,|chartDirectional v φ x|≤C)
    (h : ℝ) (hn : h≠0) (x : E) :
    |actualChartDifference φ v h x|≤C := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
  let q := fun t : ℝ=>chartDirectional v φ (x+t • (h • v))
  have qC : Continuous q := ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have II : Integrable q ν := (qC.intervalIntegrable 0 1).1
  rw [chartDifference_real_average hφ v x h hn]
  change |∫ t,q t ∂ν|≤C
  calc
    _≤∫ t,|q t| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) q
    _≤∫ _ : ℝ,C ∂ν := integral_mono II.abs (integrable_const _) (fun t=>b _)
    _=C := by simp

variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1300000 in
theorem actual_difference_pairing_limit
    {Ω : Opens E} {u φ : E→ℝ} (uI : Integrable u μ)
    (hφ : SmoothLocalTest Ω φ) (v : E) (h : ℕ→ℝ) (hn : ∀ n,h n≠0)
    (rt : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,actualChartDifference u v (h n) x*φ x ∂μ) atTop
      (𝓝 (-(∫ x,chartDirectional v φ x*u x ∂μ))) := by
  obtain ⟨C,_,B⟩ := chart_compact_test_direction_bound hφ.1 hφ.2.1 v
  have r : Tendsto (fun n=> -h n) atTop (𝓝 (0:ℝ)) := by simpa only [neg_zero] using rt.neg
  have NN (n : ℕ) : -h n≠0 := neg_ne_zero.mpr (hn n)
  have meas (n : ℕ) : AEStronglyMeasurable (fun x=>actualChartDifference φ v (-h n) x*u x) μ := by
    have Q : Continuous (actualChartDifference φ v (-h n)) :=
      ((hφ.1.continuous.comp (continuous_id.add continuous_const)).sub hφ.1.continuous).div_const _
    exact Q.aestronglyMeasurable.mul uI.aestronglyMeasurable
  have point : ∀ᵐ x ∂μ,Tendsto (fun n=>actualChartDifference φ v (-h n) x*u x) atTop
      (𝓝 (chartDirectional v φ x*u x)) :=
    ae_of_all _ (fun x=>
      (actualChartDifference_tendsto_directional v x (hφ.1.differentiable (by simp) x)
        (fun n=> -h n) NN r).mul_const (u x))
  have H := tendsto_integral_of_dominated_convergence (fun x=>C*|u x|) meas (uI.abs.const_mul C)
    (fun n=>ae_of_all _ (fun x=>by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (chartDifference_real_uniform hφ.1 v C B (-h n) (NN n) x)
        (abs_nonneg _))) point
  exact H.neg.congr (fun n=>(actualChartDifference_adjoint uI hφ v (h n)).symm)

#print axioms chartDifference_real_uniform
#print axioms actual_difference_pairing_limit
end
end EMClassification.Tod3.SpinWeak

