import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Logic.Relation
open Set
namespace EMClassification

/-- Two actual chronological subarcs sharing the same varied joint
cannot evade a crossing by moving the joint off the swept slice.
One has a crossing in its interior unless the joint itself is it. -/
theorem other_end_two_shortened_arcs_share_actual_patch_crossing
    {P : Type*} (S : P → P → Prop)
    (trans : ∀ {x y z}, S x y → S y z → S x z)
    (l r : ℝ) (hl : 0 < l) (hl' : l < 1) (hr : 0 < r) (hr' : r < 1)
    (c d : ℝ → P) (h : P → ℝ) (join : c 1 = d 0)
    (hc : ContinuousOn (h ∘ c) (Icc l 1)) (hd : ContinuousOn (h ∘ d) (Icc 0 r))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, t < u → S (c t) (c u))
    (ht : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, t < u → S (d t) (d u))
    (hL : h (c l) < 0) (hR : 0 < h (d r)) :
    (∃ t ∈ Icc l 1, h (c t) = 0 ∧ S (c 0) (c t) ∧ S (c t) (d 1)) ∨
      ∃ t ∈ Icc 0 r, h (d t) = 0 ∧ S (c 0) (d t) ∧ S (d t) (d 1) := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hCj : S (c 0) (d 0) := join ▸ hs 0 h0 1 h1 zero_lt_one
  have hDj : S (c 1) (d 1) := join.symm ▸ ht 0 h0 1 h1 zero_lt_one
  by_cases hJ : 0 ≤ h (c 1)
  · obtain ⟨t,hₜ,hz⟩ := intermediate_value_Icc hl'.le hc ⟨hL.le,hJ⟩
    have hₜ' : t ∈ Icc (0:ℝ) 1 := ⟨hl.le.trans hₜ.1,hₜ.2⟩
    refine Or.inl ⟨t,hₜ,hz,hs 0 h0 t hₜ' (hl.trans_le hₜ.1),?_⟩
    rcases lt_or_eq_of_le hₜ.2 with h | rfl
    · exact trans (hs t hₜ' 1 h1 h) hDj
    · exact hDj
  · have hJ' : h (d 0) ≤ 0 := by rw [←join]; exact le_of_not_ge hJ
    obtain ⟨t,hₜ,hz⟩ := intermediate_value_Icc hr.le hd ⟨hJ',hR.le⟩
    have hₜ' : t ∈ Icc (0:ℝ) 1 := ⟨hₜ.1,hₜ.2.trans hr'.le⟩
    refine Or.inr ⟨t,hₜ,hz,?_,ht t hₜ' 1 h1 (hₜ.2.trans_lt hr')⟩
    rcases lt_or_eq_of_le hₜ.1 with h | he
    · exact trans hCj (ht 0 h0 t hₜ' h)
    · rwa [←he]

end EMClassification
#print axioms EMClassification.other_end_two_shortened_arcs_share_actual_patch_crossing