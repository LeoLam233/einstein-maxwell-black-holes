import HORIZON_MOSER_NUMERIC_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped Topology
namespace EMClassification
noncomputable section

def horizonMoserP (j : ℕ) : ℝ := 2*(3:ℝ)^j
def horizonMoserGap (j : ℕ) : ℝ := ((2:ℝ)^(j+3))⁻¹

/-- The actual exponent/radius choice gives a finite product of
the C30R p⁴/cutoff-gap² factors. This explicitly identifies the
input to the discrete checked iteration. -/
theorem horizon_moser_actual_log_factor {C : ℝ} (hC : 1 ≤ C) :
    ∃ e : ℕ → ℝ, Summable e ∧ (∀ j, 0 ≤ e j) ∧
      ∀ j, Real.exp (e j) = (C*(horizonMoserP j)^4/(horizonMoserGap j)^2) ^
        (horizonMoserP j)⁻¹ := by
  let c := Real.log C + 10*Real.log 2
  let d := 4*Real.log 3 + 2*Real.log 2
  let e := fun j : ℕ => (c+d*(j:ℝ))/horizonMoserP j
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg hC) (by positivity)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hP (j : ℕ) : 0 < horizonMoserP j := by unfold horizonMoserP; positivity
  have hGp (j : ℕ) : 0 < horizonMoserGap j := by unfold horizonMoserGap; positivity
  have he (j : ℕ) : 0 ≤ e j :=
    div_nonneg (add_nonneg hc (mul_nonneg hd (Nat.cast_nonneg j))) (hP j).le
  refine ⟨e,?_,he,?_⟩
  · have hh := horizon_moser_log_series.mul_left ((c+d)/2)
    apply Summable.of_nonneg_of_le he _ hh
    intro j
    have h := mul_le_mul_of_nonneg_right
      (show (c+d*(j:ℝ))/2 ≤ ((c+d)/2)*(1+(j:ℝ)) by
        nlinarith only [hc,hd,mul_nonneg hc (Nat.cast_nonneg j)])
      (show 0 ≤ (1/3:ℝ)^j by positivity)
    convert h using 1 <;> simp only [e,horizonMoserP,div_eq_mul_inv,mul_inv,
      inv_pow,one_mul] <;> ring
  · intro j
    have hCp : 0 < C := by linarith
    have hBase : 0 < C*(horizonMoserP j)^4/(horizonMoserGap j)^2 :=
      div_pos (mul_pos hCp (pow_pos (hP j) _)) (pow_pos (hGp j) _)
    rw [Real.rpow_def_of_pos hBase]
    congr 1
    have hL : Real.log (C*(horizonMoserP j)^4/(horizonMoserGap j)^2) =
        c+d*(j:ℝ) := by
      rw [Real.log_div (mul_ne_zero hCp.ne' (pow_ne_zero _ (hP j).ne'))
        (pow_ne_zero _ (hGp j).ne'),Real.log_mul hCp.ne' (pow_ne_zero _ (hP j).ne'),
        Real.log_pow,Real.log_pow]
      unfold horizonMoserP horizonMoserGap
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)),Real.log_pow,Real.log_inv,Real.log_pow]
      push_cast
      dsimp only [c,d]
      ring
    rw [hL]
    rfl

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_log_factor

