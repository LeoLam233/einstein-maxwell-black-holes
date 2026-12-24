import RAY_ACTUAL_GRAM_AREA_R3
import JACOBI_AREA_AT_ZEROS_R2
import Mathlib.Analysis.Real.Sqrt

open Set
namespace EMClassification

/-- A positive two-by-two screen Gram determinant allows Gram-Schmidt,
and converts its expansion sign to the derivative sign of the same
determinant. The variation pair need not be orthonormal. -/
theorem rayGramDet_rate_nonneg {a b d x y z w : ℝ}
    (ha : 0 ≤ a) (hD : 0 < rayGramDet a b d)
    (htr : 0 ≤ x/a + (w-(b/a)*(y+z)+(b/a)^2*x)/(d-b*b/a)) :
    0 ≤ 2 * (d*x-b*(y+z)+a*w) := by
  have ha' : 0 < a := by
    refine lt_of_le_of_ne ha ?_
    intro hn
    rw [← hn,rayGramDet,zero_mul,zero_sub] at hD
    exact (not_lt_of_ge (mul_self_nonneg b)) (neg_pos.mp hD)
  have he : 0 < d-b*b/a := by
    rw [sub_pos, div_lt_iff₀ ha']
    unfold rayGramDet at hD
    nlinarith only [hD]
  rw [← rayGramDet_orthonormal_trace ha'.ne' he.ne']
  exact mul_nonneg (by norm_num) (mul_nonneg hD.le htr)

/-- The actual screen area is the square root of the Gram determinant.
This passes through zeros without differentiating its square root there.
The negative sign reverses future-oriented expansion to past ray time. -/
theorem rayGramArea_antitone {a b : ℝ} {D D' : ℝ → ℝ}
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt D (D' t) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hs : ∀ t ∈ Ioo a b, 0 < D t → D' t ≤ 0) :
    AntitoneOn (fun t => Real.sqrt (D t)) (Icc a b) := by
  have h := jacobiArea_antitone_past_zeros D D' hc hd (fun t ht hz =>
    have hD := hn t (Ioo_subset_Icc_self ht)
    mul_nonpos_of_nonneg_of_nonpos hD (hs t ht (lt_of_le_of_ne hD (Ne.symm hz))))
  intro x hx y hy hxy
  apply Real.sqrt_le_sqrt
  simpa only [abs_of_nonneg (hn x hx), abs_of_nonneg (hn y hy)] using h hx hy hxy

end EMClassification
#print axioms EMClassification.rayGramDet_rate_nonneg
#print axioms EMClassification.rayGramArea_antitone

