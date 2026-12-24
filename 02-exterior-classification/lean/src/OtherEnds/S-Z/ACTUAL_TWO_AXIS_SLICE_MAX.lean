import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
open Set
namespace EMClassification
noncomputable section

/-- In the genuine two-axis slice write A=s+f(s), B=s-f(s).
A slope deficit below 1 gives a common strict increase, so the
max of the two individual zeros is the exact exterior boundary. -/
theorem other_end_actual_two_axis_slice_first_positive_is_max
    (f : ℝ → ℝ) (K a b : ℝ) (hK : K < 1)
    (hLip : ∀ u v, |f v-f u| ≤ K*|v-u|)
    (ha : a+f a = 0) (hb : b-f b = 0) (s : ℝ) :
    (0 < s+f s ∧ 0 < s-f s) ↔ max a b < s := by
  have hm {u v : ℝ} (h : u < v) :
      (u+f u < v+f v) ∧ (u-f u < v-f v) := by
    have h₁ := hLip u v
    rw [abs_of_pos (sub_pos.mpr h)] at h₁
    have h₂ := (abs_le.mp h₁).1
    have h₃ := (abs_le.mp h₁).2
    have h₄ : K*(v-u) < v-u := by
      simpa only [one_mul] using (mul_lt_mul_of_pos_right hK (sub_pos.mpr h))
    constructor <;> linarith
  have hA : 0 < s+f s ↔ a < s := by
    constructor
    · intro h
      by_contra! hle
      rcases hle.lt_or_eq with hlt|he
      · have hn := (hm hlt).1
        linarith
      · rw [he,ha] at h
        exact (lt_irrefl 0) h
    · intro h
      have h' := (hm h).1
      rwa [ha] at h'
  have hB : 0 < s-f s ↔ b < s := by
    constructor
    · intro h
      by_contra! hle
      rcases hle.lt_or_eq with hlt|he
      · have hn := (hm hlt).2
        linarith
      · rw [he,hb] at h
        exact (lt_irrefl 0) h
    · intro h
      have h' := (hm h).2
      rwa [hb] at h'
  rw [hA,hB,max_lt_iff]

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_axis_slice_first_positive_is_max