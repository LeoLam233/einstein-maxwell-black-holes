import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace EMClassification

/-- The area squared of two variations perpendicular to a null generator
is the determinant of their two-by-two metric Gram matrix. -/
def rayGramDet (a b d : ℝ) : ℝ := a*d-b*b

/-- The derivative in future affine time; x,y,z,w are the jet pairings
g(J,DJ), g(K,DJ), g(J,DK), g(K,DK). -/
theorem rayGramDet_hasDeriv {a b d : ℝ → ℝ} {x y z w s : ℝ}
    (ha : HasDerivAt a (2*x) s) (hb : HasDerivAt b (y+z) s)
    (hd : HasDerivAt d (2*w) s) :
    HasDerivAt (fun t => rayGramDet (a t) (b t) (d t))
      (2 * (d s * x - b s * (y+z) + a s * w)) s := by
  unfold rayGramDet
  have h := HasDerivAt.sub (ha.mul hd) (hb.mul hb)
  have he : (2*x)*d s + a s*(2*w) - ((y+z)*b s + b s*(y+z)) =
      2 * (d s * x - b s * (y+z) + a s * w) := by ring
  rw [← he]
  exact h

/-- The same contraction in the orthonormalized screen basis, computed
using Gram-Schmidt. e is the square length of K minus its projection on J.
The denominator is the original Gram determinant, not a separate area. -/
theorem rayGramDet_orthonormal_trace {a b d x y z w : ℝ}
    (ha : a ≠ 0) (he : d - b*b/a ≠ 0) :
    rayGramDet a b d *
      (x/a + (w-(b/a)*(y+z)+(b/a)^2*x)/(d-b*b/a)) =
      d*x-b*(y+z)+a*w := by
  unfold rayGramDet
  have hD : a*d-b*b ≠ 0 := by
    intro h
    apply he
    apply (sub_eq_zero.mpr ?_)
    apply (eq_div_iff ha).2
    linarith only [h]
  have hD' : a*d-b^2 ≠ 0 := by simpa only [pow_two] using hD
  field_simp [ha,hD,hD']; ring

end EMClassification

#print axioms EMClassification.rayGramDet_hasDeriv
#print axioms EMClassification.rayGramDet_orthonormal_trace
