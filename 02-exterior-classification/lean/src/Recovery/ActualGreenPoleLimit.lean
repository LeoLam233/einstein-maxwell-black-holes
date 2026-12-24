import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! C30R L5318–5340: use the same incoming weighted fluxes on the
actual inner cuts. Uniform Green-kernel convergence is paired
against an L¹ charge price; one need not assume a fixed chart
measure or a pointwise density bound. This closes the limiting
step of the original Newton representation once actual Green's
formula is supplied. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem actual_inner_green_pair_limit
    {Y : Type*} [MeasurableSpace Y] (μ : ℕ→Measure Y)
    (K J : ℕ→Y→ℝ) (k q M : ℝ) (η : ℕ→ℝ)
    (Kmeas : ∀ n,AEStronglyMeasurable (K n) (μ n))
    (Jint : ∀ n,Integrable (J n) (μ n))
    (flux : ∀ n,(∫ y,J n y ∂μ n)=q)
    (totalVar : ∀ n,(∫ y,|J n y| ∂μ n)≤M)
    (gap : ∀ n,∀ᵐ y ∂μ n,|K n y-k|≤η n)
    (nonneg : ∀ n,0≤η n) (lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n=>∫ y,K n y*J n y ∂μ n) atTop (𝓝 (k*q)) := by
  let W := fun n y=>(K n y-k)*J n y
  have WI (n : ℕ) : Integrable (W n) (μ n) := by
    have U := ((Jint n).abs.const_mul (η n))
    apply U.mono' (((Kmeas n).sub aestronglyMeasurable_const).mul (Jint n).aestronglyMeasurable)
    filter_upwards [gap n] with y hy
    change ‖(K n y-k)*J n y‖≤η n*|J n y|
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have WIabs (n : ℕ) :
      |∫ y,W n y ∂μ n|≤η n*M := by
    have U : (∫ y,|W n y| ∂μ n)≤∫ y,η n*|J n y| ∂μ n := by
      apply integral_mono_ae (WI n).abs ((Jint n).abs.const_mul _)
      filter_upwards [gap n] with y hy
      change |(K n y-k)*J n y|≤η n*|J n y|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    rw [integral_const_mul] at U
    have H : |(∫ y,W n y ∂(μ n))|≤∫ y,|W n y| ∂(μ n) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ n) (W n)
    exact H.trans (U.trans (mul_le_mul_of_nonneg_left (totalVar n) (nonneg n)))
  have E (n : ℕ) : (∫ y,K n y*J n y ∂μ n)=(∫ y,W n y ∂μ n)+k*q := by
    have F : (fun y=>K n y*J n y)=(fun y=>W n y+k*J n y) := by
      funext y
      unfold W
      ring
    rw [F,integral_add (WI n) ((Jint n).const_mul k),integral_const_mul,flux n]
  have H : Tendsto (fun n=>η n*M) atTop (𝓝 0) := by simpa using lim.mul_const M
  have W0 : Tendsto (fun n=>∫ y,W n y ∂μ n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε p
    filter_upwards [H.eventually (gt_mem_nhds p)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (WIabs n).trans_lt hn
  simpa only [E,zero_add] using W0.add_const (k*q)

theorem original_green_limit_yields_finite_poles
    {I : Type*} [Fintype I] (V : ℝ) (m G : I→ℝ)
    (first second : I→ℕ→ℝ) (outer : ℕ→ℝ)
    (green : ∀ n,4*Real.pi*V=(∑ i,(first i n-second i n))+outer n)
    (first_lim : ∀ i,Tendsto (first i) atTop (𝓝 (4*Real.pi*m i*G i)))
    (second_lim : ∀ i,Tendsto (second i) atTop (𝓝 0))
    (outer_lim : Tendsto outer atTop (𝓝 0)) :
    V=∑ i,m i*G i := by
  have F (S : Finset I) : Tendsto (fun n=>∑ i∈S,(first i n-second i n)) atTop
      (𝓝 (∑ i∈S,4*Real.pi*m i*G i)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert x s xs H =>
      simp only [Finset.sum_insert xs]
      simpa only [sub_zero] using ((first_lim x).sub (second_lim x)).add H
  have L := (F Finset.univ).add outer_lim
  have L' : Tendsto (fun _ : ℕ=>4*Real.pi*V) atTop
      (𝓝 (∑ i,4*Real.pi*m i*G i)) := by
    simpa only [←green,add_zero] using L
  have Q := tendsto_nhds_unique L' tendsto_const_nhds
  have M : ∑ i,4*Real.pi*m i*G i=4*Real.pi*(∑ i,m i*G i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>mul_assoc _ _ _)
  rw [M] at Q
  exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) Real.pi_pos).ne' Q.symm

#print axioms actual_inner_green_pair_limit
#print axioms original_green_limit_yields_finite_poles
end
end EMClassification.Tod3.Recovery
