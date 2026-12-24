import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace EMClassification
noncomputable section

/-- On the real generator tube the original s/r metric cross term
cancels the full term linear in r under affine-time/height change. -/
theorem horizon_generator_affine_cross_cancellation
    (P a κ u E dt du B Q : ℝ) (hP : P ≠ 0) :
    (-2*a*κ*(P*u)+E) * (dt/P)^2 +
        2*a*(dt/P)*(P*du+κ*u*dt)+2*(dt/P)*B+Q =
      2*a*dt*du+(E/P^2)*dt^2+2*dt*(B/P)+Q := by
  field_simp
  ring

theorem horizon_generator_affine_remainder_bound
    (P C u E : ℝ) (hP : P ≠ 0) (hE : |E| ≤ C*(P*u)^2) :
    |E/P^2| ≤ C*u^2 := by
  rw [abs_div,abs_of_nonneg (sq_nonneg P),div_le_iff₀ (sq_pos_of_ne_zero hP)]
  convert hE using 1
  ring

theorem horizon_generator_affine_mixed_bound
    (P C u B : ℝ) (hP : 0 < P) (hB : |B| ≤ C*(P*u)) :
    |B/P| ≤ C*u := by
  rw [abs_div,abs_of_pos hP,div_le_iff₀ hP]
  convert hB using 1
  ring


end
end EMClassification
#print axioms EMClassification.horizon_generator_affine_cross_cancellation
#print axioms EMClassification.horizon_generator_affine_remainder_bound
#print axioms EMClassification.horizon_generator_affine_mixed_bound
