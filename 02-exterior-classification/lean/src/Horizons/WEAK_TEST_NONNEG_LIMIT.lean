import TOD6_HORIZON_MOLLIFY_FDERIV_R4
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- Admissible approximation of a nonnegative weak test.
Both original volume terms are kept and their common integrable
bound is used to pass the inequality to the intended test. -/
theorem horizon_weak_test_nonnegative_limit
    (μ : Measure X) (F : ℕ → X → ℝ) (F₀ : X → ℝ) (b : X → ℝ)
    (hMeas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : Integrable b μ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (F₀ x)))
    (hWeak : ∀ n, 0 ≤ ∫ x, F n x ∂μ) :
    0 ≤ ∫ x, F₀ x ∂μ := by
  have h := tendsto_integral_of_dominated_convergence b hMeas hb hBound hLim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall hWeak)

end
end EMClassification
#print axioms EMClassification.horizon_weak_test_nonnegative_limit

