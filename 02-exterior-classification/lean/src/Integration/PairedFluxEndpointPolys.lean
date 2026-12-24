import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EMClassification.PairedFlux

/-- Exact endpoint lower polynomials from the paper's proof that
    the last square has positive coefficient. Their positive
    margins do not require a cutoff on α. -/
theorem paper_last_square_quadratics (α : ℝ) :
    0 < 160*α^2 - 151*α + 36 ∧ 0 < 256*α^2 - 391*α + 162 := by
  constructor
  · nlinarith only [sq_nonneg (320*α-151)]
  · nlinarith only [sq_nonneg (512*α-391)]

theorem paper_last_square_endpoint_polynomial (α ℓ : ℝ)
    (ell₀ : 0 ≤ ℓ) (ell₁ : ℓ < 1) :
    0 < 2 - α - 6*(1-ℓ)/5 +
          (6-4*ℓ-16*(1-α)*(10+4*ℓ)/9)*α/5 -
          32*ℓ*(3*α^2-3*α+1)/25 := by
  obtain ⟨a,b⟩ := paper_last_square_quadratics α
  have c := mul_pos (sub_pos.mpr ell₁) a
  have d := mul_nonneg ell₀ b.le
  have e : 2 - α - 6*(1-ℓ)/5 +
      (6-4*ℓ-16*(1-α)*(10+4*ℓ)/9)*α/5 -
      32*ℓ*(3*α^2-3*α+1)/25 =
        (1-ℓ)*(160*α^2-151*α+36)/45 +
          ℓ*(256*α^2-391*α+162)/225 := by ring
  rw [e]
  linarith only [c,d]

end EMClassification.PairedFlux
-- Unchanged original coefficient rows; explicit default-axiom audit anchors.
#print axioms EMClassification.PairedFlux.paper_last_square_quadratics
#print axioms EMClassification.PairedFlux.paper_last_square_endpoint_polynomial
