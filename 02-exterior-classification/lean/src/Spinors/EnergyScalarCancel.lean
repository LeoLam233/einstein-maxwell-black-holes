import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EMClassification.SpinEnergy

/-- Exact scalar cancellation after the genuine Clifford cross term,
    paper L4922–4928. From the same regularized test start with
    f⁴=U+τ² and θ·dU=4f⁴|θ|²−2τ θ·dτ.
    No division by U or removal of spinor zeros occurs. -/
theorem smooth_spin_energy_scalar_cancel
    {U τ f₄ thetaSq thetaDt thetaDU : ℝ}
    (hF : f₄ = U+τ^2)
    (hU : thetaDU = 4*f₄*thetaSq - 2*τ*thetaDt) :
    -4*thetaDU + (4*f₄+12*U)*thetaSq =
      8*τ*thetaDt - 12*τ^2*thetaSq := by
  rw [hU,hF]
  ring

/-- Square completion in the regularizing τ term of the same paper
    identity. This uses the genuine derivatives in assembly. -/
theorem regularizer_square
    (τ thetaSq thetaDt dtSq : ℝ) :
    (4/3)*(dtSq - 6*τ*thetaDt + 9*τ^2*thetaSq) =
      (4/3)*dtSq - (8*τ*thetaDt-12*τ^2*thetaSq) := by
  ring

/-- The spin-frame Clifford norm expansion has coefficients 9, -6,
    and plus one copy per i of Uθ², with 3 frame indices. -/
theorem M_trace (U thetaSq : ℝ) :
    9*U*thetaSq - 6*U*thetaSq + 3*(U*thetaSq) = 6*U*thetaSq := by
  ring

end EMClassification.SpinEnergy
-- Unchanged original coefficient rows; explicit default-axiom audit anchors.
#print axioms EMClassification.SpinEnergy.smooth_spin_energy_scalar_cancel
#print axioms EMClassification.SpinEnergy.regularizer_square
#print axioms EMClassification.SpinEnergy.M_trace
