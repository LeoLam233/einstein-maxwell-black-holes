import NULL_AREA_LIMIT_PAST
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification

/-- Finite truncated rays give the same interval bound on their union,
including the case in which the original generator has no last event. -/
theorem nullArea_full_fiber_cap {k : ℕ → ℝ} (hk₀ : ∀ n, 0 ≤ k n) (hk : Monotone k)
    (w : ℝ → ℝ) {C : ℝ} (hi : IntegrableOn w (⋃ n, Ioc 0 (k n)))
    (h : ∀ n, (∫ s in (0:ℝ)..k n, w s) ∈ Icc (0:ℝ) C) :
    (∫ s in ⋃ n, Ioc 0 (k n), w s) ∈ Icc (0:ℝ) C := by
  apply nullFlux_limit_past (fun n => Ioc 0 (k n)) (fun _ => measurableSet_Ioc)
    (fun a b hab => Ioc_subset_Ioc_right (hk hab)) w hi
  intro n
  simpa only [intervalIntegral.integral_of_le (hk₀ n)] using h n

/-- Integration over the original initial area measure preserves the
finite full-fiber bounds. This is an ordinary Fubini integral, not a
signed estimate that silently requires cancellation between rays. -/
theorem nullArea_integrated_fiber_cap {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsFiniteMeasure ν] {w : Y × ℝ → ℝ} (hi : Integrable w (ν.prod volume))
    (h : ∀ᵐ y ∂ν, (∫ s, w (y,s)) ∈ Icc (0:ℝ) 1) :
    (∫ p, w p ∂ν.prod volume) ∈ Icc (0:ℝ) ((ν Set.univ).toReal) := by
  rw [integral_prod _ hi]
  refine ⟨integral_nonneg_of_ae (h.mono fun _ hy => hy.1),?_⟩
  have hh : (∫ y, (∫ s : ℝ, w (y,s) ∂volume) ∂ν) ≤ ∫ _ : Y, (1:ℝ) ∂ν :=
    integral_mono_ae hi.integral_prod_left (integrable_const _) (h.mono fun _ hy => hy.2)
  simpa [integral_const,smul_eq_mul,Measure.real] using hh

end EMClassification
#print axioms EMClassification.nullArea_full_fiber_cap
#print axioms EMClassification.nullArea_integrated_fiber_cap
