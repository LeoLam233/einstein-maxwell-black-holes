import TOD6_OTHER_END_ACTUAL_NATIVE_NORMAL_SPATIAL_EQUIV
import Mathlib.Tactic.Linarith

namespace EMClassification
noncomputable section

/-- Every weakly positive covector on an actual two-sided linearized
sector belongs to the positive span of its two inward conormals.
This uses the exact two coordinate tests and does not need smooth
extension of the maximum of the two boundary functions. -/
theorem other_end_actual_double_sector_positive_dual_is_nonnegative_span
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B L : V →ₗ[ℝ] ℝ) (u w : V)
    (hAu : A u = 1) (hBu : B u = 0) (hAw : A w = 0) (hBw : B w = 1)
    (hPos : ∀ v, 0 < A v → 0 < B v → 0 ≤ L v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ v, L v = a*A v+b*B v := by
  have hKer (z : V) (hA : A z = 0) (hB : B z = 0) : L z = 0 := by
    by_contra hne
    let t := (-L u-L w-1)/L z
    have h := hPos (u+w+t • z) (by simp [hAu,hAw,hA,smul_eq_mul])
      (by simp [hBu,hBw,hB,smul_eq_mul])
    simp only [map_add,map_smul,smul_eq_mul] at h
    have ht : t * L z = -L u-L w-1 := div_mul_cancel₀ _ hne
    rw [ht] at h
    linarith
  have hReads (v : V) : L v = L u*A v+L w*B v := by
    have hA : A (v-A v • u-B v • w) = 0 := by simp [hAu,hAw,smul_eq_mul]
    have hB : B (v-A v • u-B v • w) = 0 := by simp [hBu,hBw,smul_eq_mul]
    have hh := hKer _ hA hB
    simp only [map_sub,map_smul,smul_eq_mul] at hh
    rw [mul_comm (L u),mul_comm (L w)]
    linarith
  have ha : 0 ≤ L u := by
    by_contra h
    let t := (|L w|+1)/(-L u)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr (lt_of_not_ge h))
    have hq := hPos (t • u+w) (by simpa [hAu,hAw,smul_eq_mul] using ht)
      (by simp [hBu,hBw,smul_eq_mul])
    have hT : t*(-L u) = |L w|+1 := div_mul_cancel₀ _ (neg_pos.mpr (lt_of_not_ge h)).ne'
    simp only [map_add,map_smul,smul_eq_mul] at hq
    rw [mul_neg] at hT
    linarith only [hT,hq,le_abs_self (L w)]
  have hb : 0 ≤ L w := by
    by_contra h
    let t := (|L u|+1)/(-L w)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr (lt_of_not_ge h))
    have hq := hPos (u+t • w) (by simp [hAu,hAw,smul_eq_mul])
      (by simpa [hBu,hBw,smul_eq_mul] using ht)
    have hT : t*(-L w) = |L u|+1 := div_mul_cancel₀ _ (neg_pos.mpr (lt_of_not_ge h)).ne'
    simp only [map_add,map_smul,smul_eq_mul] at hq
    rw [mul_neg] at hT
    linarith only [hT,hq,le_abs_self (L u)]
  exact ⟨L u,L w,ha,hb,hReads⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_double_sector_positive_dual_is_nonnegative_span