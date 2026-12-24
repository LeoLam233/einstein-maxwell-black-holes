import HORIZON_GRAPH_FLUX_DIFFERENCE_R3
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
namespace EMClassification
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

/-- In adapted null-generator parameters, constant screen area
along the generator makes the true compact-test flux zero.
This is the Fubini/FTC step and does not discard a boundary term:
the two endpoint traces are both explicitly zero. -/
theorem horizon_upper_support_zero_area_flux
    (μ : Measure Y) (w : Y → ℝ) (ψ Dψ : ℝ → Y → ℝ)
    (a b : ℝ)
    (hD : ∀ y k, k ∈ uIcc a b → HasDerivAt (fun s => ψ s y) (Dψ k y) k)
    (hInt : ∀ y, IntervalIntegrable (fun k => Dψ k y) volume a b)
    (hEnd : ∀ y, ψ a y = 0 ∧ ψ b y = 0) :
    (∫ y, w y * (∫ k in a..b, Dψ k y) ∂μ) = 0 := by
  have hOne (y : Y) : (∫ k in a..b, Dψ k y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hD y) (hInt y),
      (hEnd y).1,(hEnd y).2,sub_zero]
  simp only [hOne,mul_zero,integral_zero]

end
end EMClassification
#print axioms EMClassification.horizon_upper_support_zero_area_flux

