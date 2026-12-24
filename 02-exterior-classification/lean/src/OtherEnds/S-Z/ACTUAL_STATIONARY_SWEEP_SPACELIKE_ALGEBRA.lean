import TOD6_OTHER_END_ACTUAL_CUT_TRANSVERSE_AXIS_FRAME
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pull the actual Lorentz form back to a plane swept by the stationary
flow. A strictly larger spatial normal component than the lapse makes
the three-plane spacelike, regardless of the tangential shift. -/
theorem other_end_stationary_sweep_positive_quadratic
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hPos : ∀ v ≠ 0, 0 < h v v)
    (n N : ℝ) (hMargin : |N| < n)
    (Y w : V) (c : ℝ) (hNonzero : c ≠ 0 ∨ w ≠ 0) :
    0 < c^2 * (n^2-N^2) + h (w+c • Y) (w+c • Y) := by
  have hN : N^2 < n^2 := by
    have hp := pow_lt_pow_left₀ hMargin (abs_nonneg N) (show (2:ℕ) ≠ 0 by decide)
    simpa only [sq_abs] using hp
  have hNN : ∀ u, 0 ≤ h u u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · exact (hPos u hu).le
  rcases hNonzero with hc|hw
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hN)) (hNN _)
  · by_cases hc : c = 0
    · simpa only [hc,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_smul,add_zero,zero_add] using hPos w hw
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hN)) (hNN _)

end
end EMClassification
#print axioms EMClassification.other_end_stationary_sweep_positive_quadratic

