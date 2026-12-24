import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EMClassification.PairedFlux

noncomputable def lastSquareCoeff (u ρ σ x z : ℝ) : ℝ :=
  (1+u)*(2*ρ-ρ^2-2*x+4*ρ*σ*z)-u*(1+σ*z)^2

/-- The true source D_z is monotone on the permitted z range. This
    finite-difference form is precisely the paper's derivative bound
    and uses σ≤ρ and 2ρ−uδ=2mδ, not any substitution for electric flux. -/
theorem lastSquareCoeff_monotone
    {u ρ σ x z w δ m : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ σ)
    (sr : σ ≤ ρ) (δdef : δ = 1-ρ) (identify : 2*ρ-u*δ = 2*m*δ)
    (hzw : z ≤ w) (hw : w ≤ 1) :
    (w-z) * (4*σ*m*δ) ≤ lastSquareCoeff u ρ σ x w - lastSquareCoeff u ρ σ x z := by
  have h1 : σ*1 ≤ ρ := by rw [mul_one]; exact sr
  have sz : σ*z ≤ ρ := (mul_le_mul_of_nonneg_left (hzw.trans hw) hs).trans h1
  have sw : σ*w ≤ ρ := (mul_le_mul_of_nonneg_left hw hs).trans h1
  have hA : u*((1+σ*z)+(1+σ*w)) ≤ u*(2+2*ρ) :=
    mul_le_mul_of_nonneg_left (by linarith only [sz,sw]) hu
  have lower : 4*m*δ ≤ 4*(1+u)*ρ-u*((1+σ*z)+(1+σ*w)) := by
    rw [δdef] at identify ⊢
    nlinarith only [hA,identify]
  have out := mul_le_mul_of_nonneg_left lower (mul_nonneg (sub_nonneg.mpr hzw) hs)
  have id : lastSquareCoeff u ρ σ x w - lastSquareCoeff u ρ σ x z =
      ((w-z)*σ)*(4*(1+u)*ρ-u*((1+σ*z)+(1+σ*w))) := by
    unfold lastSquareCoeff
    ring
  rw [id]
  calc
    _ = ((w-z)*σ)*(4*m*δ) := by ring
    _ ≤ _ := out

end EMClassification.PairedFlux

-- Unchanged original coefficient rows; explicit default-axiom audit anchors.
#print axioms EMClassification.PairedFlux.lastSquareCoeff_monotone
