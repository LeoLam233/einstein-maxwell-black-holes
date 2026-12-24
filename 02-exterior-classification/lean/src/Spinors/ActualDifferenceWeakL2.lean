import integration_tod3.SpinActualDifferencePairingLimit
import integration_tod3.SpinActualBoundedPairingsRiesz
import Mathlib.MeasureTheory.Function.L2Space

/-! The exact C30R local H² identification: the L² bounds for the
true difference quotients on the inner open chart give one actual
L² weak derivative there. The output uses the same coordinate
Lebesgue measure and the same input function, not a differentiable
representative selected before taking the limit. -/
namespace EMClassification.Tod3.SpinWeak

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ContDiff ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem tested_integral_restrict_to_chart {Ω : Opens E} {φ : E→ℝ}
    (p : SmoothLocalTest Ω φ) (g : E→ℝ) :
    (∫ x,φ x*g x ∂μ.restrict Ω)=(∫ x,φ x*g x ∂μ) := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  exact ae_of_all μ (fun x hx=>by
    have V : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (p.2.2 h))
    rw [V,zero_mul])

set_option maxHeartbeats 1200000 in
theorem actual_bounded_difference_weak_L2_derivative
    (Ω : Opens E) (u : E→ℝ) (uI : Integrable u μ) (v : E)
    (h : ℕ→ℝ) (hn : ∀ n,h n≠0) (hr : Tendsto h atTop (𝓝 0))
    (H : ∀ n,MemLp (actualChartDifference u v (h n)) 2 (μ.restrict Ω))
    (C : ℝ) (C₀ : 0≤C)
    (B : ∀ n,‖(H n).toLp (actualChartDifference u v (h n))‖≤C) :
    ∃ g : Lp ℝ 2 (μ.restrict Ω),‖g‖≤C ∧ TestedWeakDerivative μ Ω v u g := by
  let a := fun n=>(H n).toLp (actualChartDifference u v (h n))
  obtain ⟨g,gN,G⟩ := actual_bounded_pairing_limits_riesz a C C₀ B
  refine ⟨g,gN,?_⟩
  intro φ p
  have P : MemLp φ 2 (μ.restrict Ω) :=
    (p.1.continuous.memLp_of_hasCompactSupport p.2.1 (μ:=μ) (p:=2)).restrict Ω
  let V := P.toLp φ
  have ap (n : ℕ) : inner ℝ (a n) V =
      ∫ x,actualChartDifference u v (h n) x*φ x ∂μ := by
    calc
      inner ℝ (a n) V=∫ x,φ x*actualChartDifference u v (h n) x ∂μ.restrict Ω := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp (H n),MemLp.coeFn_toLp P] with x rn rp
        change a n x=actualChartDifference u v (h n) x at rn
        change V x=φ x at rp
        rw [rn,rp,Real.inner_apply,mul_comm]
      _=∫ x,φ x*actualChartDifference u v (h n) x ∂μ := tested_integral_restrict_to_chart p _
      _=_ := by simp only [mul_comm]
  have kp := actual_difference_pairing_limit uI p v h hn hr
  have exactRead : inner ℝ g V=-(∫ x,chartDirectional v φ x*u x ∂μ) :=
    G V _ (kp.congr (fun n=>(ap n).symm))
  rw [←exactRead,MeasureTheory.L2.inner_def,←tested_integral_restrict_to_chart p g]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp P] with x rp
  change V x=φ x at rp
  rw [rp,Real.inner_apply,mul_comm]

#print axioms actual_bounded_difference_weak_L2_derivative
end
end EMClassification.Tod3.SpinWeak

