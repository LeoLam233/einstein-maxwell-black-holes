import integration_tod3.PairedFluxDMonotone
import integration_tod3.PairedFluxZMonotone
import Mathlib.Tactic.Linarith

/-! C30R L4681–4697. Strict positivity of the coefficient of the last
square, at the true threshold, including the physical case W=0. -/
namespace EMClassification.PairedFlux

theorem source_last_square_threshold {δ ℓ α x : ℝ}
    (d : 0 < δ) (l : 0 ≤ ℓ) (l₁ : ℓ < 1)
    (a : 0 < α) (a₁ : α ≤ 1)
    (scale : 1-α=(1+ℓ)*δ) (x₀ : 0 ≤ x) (xx : x ≤ α^2) :
    3*(W1 δ x-2*ℓ*δ^2)/(5*δ) < dAtThreshold δ ℓ x := by
  have j₁ : (1+2*ℓ)*δ^2 ≤ (1-α)^2 := by
    rw [scale]
    nlinarith only [sq_nonneg (ℓ*δ)]
  have j₂ : (1+2*ℓ)*δ ≤ (1-α)*(10+4*ℓ)/9 := by
    rw [scale]
    have k := mul_nonneg d.le (sq_nonneg (2*ℓ-1))
    nlinarith only [k]
  have cj : α^3 ≤ 3*α^2-3*α+1 := by
    nlinarith only [pow_nonneg (sub_nonneg.mpr a₁) 3]
  have j₂' := mul_le_mul_of_nonneg_right j₂
    (show 0 ≤ 16*α^2/5 by positivity)
  have cj' := mul_le_mul_of_nonneg_right cj
    (show 0 ≤ 32*ℓ*α/25 by positivity)
  have er := mul_pos a (paper_last_square_endpoint_polynomial α ℓ l l₁)
  have ed : 6*(1-ℓ)*α/5 < dAtThreshold δ ℓ (α^2) := by
    unfold dAtThreshold
    dsimp only
    nlinarith only [j₁,j₂',cj',er]
  have Wex : W1 δ (α^2)-2*ℓ*δ^2 = 2*α*δ*(1-ℓ)-ℓ^2*δ^2 := by
    have row : α=1-(1+ℓ)*δ := by linarith only [scale]
    rw [row]
    unfold W1
    ring
  have Wle : 3*(W1 δ (α^2)-2*ℓ*δ^2)/(5*δ) ≤ 6*(1-ℓ)*α/5 := by
    apply (div_le_iff₀ (show 0 < 5*δ by positivity)).2
    rw [Wex]
    nlinarith only [sq_nonneg (ℓ*δ)]
  have epos : 0 < dDifference δ ℓ (α^2) :=
    sub_pos.mpr (Wle.trans_lt ed)
  have h := epos.trans_le (dDifference_anti d l x₀ xx)
  exact sub_pos.mp h

theorem source_last_square_positive {δ ℓ α x : ℝ}
    (d : 0 < δ) (l : 0 ≤ ℓ) (l₁ : ℓ < 1)
    (a : 0 < α) (a₁ : α ≤ 1) (scale : 1-α=(1+ℓ)*δ)
    (x₀ : 0 ≤ x) (xx : x ≤ α^2) (w : 0 ≤ W1 δ x-2*ℓ*δ^2) :
    0 < dAtThreshold δ ℓ x :=
  (div_nonneg (mul_nonneg (by norm_num) w) (by positivity)).trans_lt
    (source_last_square_threshold d l l₁ a a₁ scale x₀ xx)

#print axioms source_last_square_threshold
#print axioms source_last_square_positive

end EMClassification.PairedFlux
