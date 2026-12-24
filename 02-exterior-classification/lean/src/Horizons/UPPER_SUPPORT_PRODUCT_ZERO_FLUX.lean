import TOD6_HORIZON_UPPER_SUPPORT_ZERO_FLUX
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Fubini with the actual generator as the inner integration variable.
The screen weight has no generator dependence; simultaneous support
of the two endpoint traces kills the full product integral. -/
theorem horizon_upper_support_product_zero_flux
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (w : Y → ℝ) (ψ Dψ : ℝ → Y → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hD : ∀ y k, k ∈ uIcc a b → HasDerivAt (fun s => ψ s y) (Dψ k y) k)
    (hInt : ∀ y, IntervalIntegrable (fun k => Dψ k y) volume a b)
    (hEnd : ∀ y, ψ a y = 0 ∧ ψ b y = 0)
    (hF : Integrable (fun p : Y × ℝ => w p.1 * Dψ p.2 p.1)
      (μ.prod ((volume : Measure ℝ).restrict (Ioc a b)))) :
    (∫ p : Y × ℝ, w p.1 * Dψ p.2 p.1
      ∂(μ.prod ((volume : Measure ℝ).restrict (Ioc a b)))) = 0 := by
  rw [integral_prod _ hF]
  simp_rw [integral_const_mul,← intervalIntegral.integral_of_le hab]
  exact horizon_upper_support_zero_area_flux μ w ψ Dψ a b hD hInt hEnd

end
end EMClassification
#print axioms EMClassification.horizon_upper_support_product_zero_flux
