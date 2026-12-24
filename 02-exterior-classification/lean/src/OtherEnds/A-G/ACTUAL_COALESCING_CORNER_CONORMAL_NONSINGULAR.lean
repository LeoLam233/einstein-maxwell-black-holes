import TOD6_OTHER_END_ACTUAL_CORNER_COALESCENCE_RATES_R2
import Mathlib.Tactic.Linarith
open Set
namespace EMClassification
noncomputable section

/-- Exact two-row determinant in the original positive spatial metric.
The two nearly coincident *future* directions are independent on the
corner. No uniform lower bound for their gap is assumed. The inward
pair differs by the one physical sign, and has the same nonzero
determinant. -/
theorem other_end_coalescing_original_corner_conormal_matrix_nonsingular
    (s d : ℝ) (hd : 0 < d) (hsmall : d < 1) (hs : d^2 = 2-2*s) :
    0 < 1-s^2 ∧ ∀ a b : ℝ, a+b*s = 0 → a*s+b = 0 → a=0 ∧ b=0 := by
  have hd2 : 0 < d^2 := sq_pos_of_pos hd
  have hd2' : d^2 < 1 := by nlinarith [mul_pos hd (sub_pos.mpr hsmall)]
  have hs₁ : s < 1 := by linarith
  have hs₀ : -1 < s := by linarith
  have hp : 0 < 1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs₁) (add_pos_of_pos_of_nonneg
    (show 0 < 1 from zero_lt_one) (show 0 ≤ s by linarith))]
  refine ⟨hp,?_⟩
  intro a b h₁ h₂
  have ha : a = -(b*s) := by linarith
  rw [ha] at h₂
  have hb : b * (1-s^2) = 0 := by nlinarith only [h₂]
  have h0 := (mul_eq_zero.mp hb).resolve_right hp.ne'
  exact ⟨by simpa [h0] using ha,h0⟩

end
end EMClassification
#print axioms EMClassification.other_end_coalescing_original_corner_conormal_matrix_nonsingular
