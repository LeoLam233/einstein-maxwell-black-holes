import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
open Set
namespace EMClassification

/-- The two true physical normal pairings can be followed across a
switch of the upper-envelope branch without an extra jump. Only the
pairing must agree on the shared edge, not the two full normals. -/
theorem other_end_actual_switched_pairing_no_jump_cost
    (a b L : ℝ) (hab : a ≤ b) (w f g : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b))
    (hEq : ∀ t ∈ Icc a b, w t = 0 → f t = g t)
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |f v-f u| ≤ L*(v-u))
    (hg : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |g v-g u| ≤ L*(v-u)) :
    |(if 0 ≤ w b then f b else g b)-(if 0 ≤ w a then f a else g a)| ≤ L*(b-a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  by_cases hA : 0 ≤ w a <;> by_cases hB : 0 ≤ w b
  · simpa [hA,hB] using hf a ha b hb hab
  · have hneg : ContinuousOn (fun t => -w t) (Icc a b) := hw.neg
    obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc hab hneg
      ⟨neg_nonpos.mpr hA,neg_nonneg.mpr (le_of_not_ge hB)⟩
    have hz : w t = 0 := neg_eq_zero.mp ht0
    have h1 := hf a ha t ht ht.1
    have h2 := hg t ht b hb ht.2
    rw [hEq t ht hz] at h1
    simp [hB,hA]
    calc
      |g b-f a| = |(g b-g t)+(g t-f a)| := by ring_nf
      _ ≤ |g b-g t|+|g t-f a| := abs_add_le _ _
      _ ≤ L*(b-a) := by linarith
  · obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc hab hw
      ⟨le_of_not_ge hA,hB⟩
    have h1 := hg a ha t ht ht.1
    have h2 := hf t ht b hb ht.2
    rw [← hEq t ht ht0] at h1
    simp [hB,hA]
    calc
      |f b-g a| = |(f b-f t)+(f t-g a)| := by ring_nf
      _ ≤ |f b-f t|+|f t-g a| := abs_add_le _ _
      _ ≤ L*(b-a) := by linarith
  · simpa [hA,hB] using hg a ha b hb hab

end EMClassification
#print axioms EMClassification.other_end_actual_switched_pairing_no_jump_cost