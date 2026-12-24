import TOD6_HORIZON_MOSER_LOG_ALGEBRA_R5
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- Meaning of the tested logarithmic weak inequality.
The identity is evaluated at the actual differentiated test
quotient and preserves the entire drift inside the flux. -/
theorem horizon_moser_log_weak_transfer
    (μ : Measure X) (a b c Dv Dψ : X → ι → ℝ)
    (v ψ d : X → ℝ) (τ : ℝ)
    (hτ : ∀ᵐ x ∂μ, v x+τ ≠ 0) :
    let Dz := fun x i => -(Dv x i)/(v x+τ)
    let P := fun x i => -(a x i + b x i*v x)/(v x+τ)
    let weak := fun x =>
      (∑ i, (a x i + b x i*v x) * (Dψ x i/(v x+τ) - ψ x*Dv x i/(v x+τ)^2)) +
        ((∑ i, c x i*Dv x i)+d x*v x)*(ψ x/(v x+τ))
    (0 ≤ ∫ x, weak x ∂μ) →
    0 ≤ ∫ x, -(∑ i, P x i*Dψ x i) -
      ψ x*((∑ i, (P x i+c x i)*Dz x i)-d x*v x/(v x+τ)) ∂μ := by
  dsimp only
  intro hh
  have hEq : ∀ᵐ x ∂μ,
      (∑ i, (a x i+b x i*v x)*(Dψ x i/(v x+τ)-ψ x*Dv x i/(v x+τ)^2)) +
        ((∑ i, c x i*Dv x i)+d x*v x)*(ψ x/(v x+τ)) =
      -(∑ i, (-(a x i+b x i*v x)/(v x+τ))*Dψ x i) -
        ψ x*((∑ i, (-(a x i+b x i*v x)/(v x+τ)+c x i)*(-(Dv x i)/(v x+τ))) -
          d x*v x/(v x+τ)) := by
    filter_upwards [hτ] with x hx
    exact horizon_log_test_flux_identity (a x) (b x) (c x) (Dv x) (Dψ x) (v x) τ (ψ x) (d x) hx
  exact hh.trans_eq (integral_congr_ae hEq)

end
end EMClassification
#print axioms EMClassification.horizon_moser_log_weak_transfer

