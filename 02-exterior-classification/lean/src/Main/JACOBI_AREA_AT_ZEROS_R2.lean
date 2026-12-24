import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

open Set

namespace EMClassification

/-- For the real determinant of the original screen Jacobi matrix, the
area remains antitone through singular points. Square the determinant before
applying the derivative criterion; no differentiability of abs at zero. -/
theorem jacobiArea_antitone_past_zeros {a b : ℝ} (D D' : ℝ → ℝ)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt D (D' t) t)
    (hs : ∀ t ∈ Ioo a b, D t ≠ 0 → D t * D' t ≤ 0) :
    AntitoneOn (fun t => |D t|) (Icc a b) := by
  have hmono : AntitoneOn (fun t => D t ^ 2) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => 2 * (D t * D' t)) (convex_Icc _ _)
    · exact hc.pow 2
    · intro t ht
      rw [interior_Icc] at ht
      simpa [mul_assoc] using ((hd t ht).fun_pow 2).hasDerivWithinAt (s := interior (Icc a b))
    · intro t ht
      rw [interior_Icc] at ht
      by_cases h : D t = 0
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hs t ht h)
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  have habs : |D y| ^ 2 ≤ |D x| ^ 2 := by simpa only [sq_abs] using h
  by_contra! hb
  have hp : 0 < (|D y| - |D x|) * (|D y| + |D x|) :=
    mul_pos (sub_pos.2 hb) (by linarith [abs_nonneg (D x)])
  nlinarith only [hp, habs]

end EMClassification

#print axioms EMClassification.jacobiArea_antitone_past_zeros
