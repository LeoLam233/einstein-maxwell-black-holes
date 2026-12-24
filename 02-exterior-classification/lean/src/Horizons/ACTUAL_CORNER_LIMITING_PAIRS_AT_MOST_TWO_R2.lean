import TOD6_HORIZON_ACTUAL_CORNER_COMMON_UNIT_CONE_DIRECTION_R3

open Set
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- A set of limiting *pairs* (not just gradients of their difference)
has at most two members if distinct pairs have opposite directions.
The nonvanishing gap normalization rules out any third member. -/
theorem horizon_corner_limiting_pairs_at_most_two
    {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set P) (hS : S.Nonempty) (d : P → E)
    (h0 : ∀ p ∈ S, d p ≠ 0)
    (hOpp : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ‖d p‖⁻¹ • d p = -(‖d q‖⁻¹ • d q)) :
    ∃ p ∈ S, (∀ x ∈ S, x = p) ∨
      ∃ q ∈ S, p ≠ q ∧ (∀ x ∈ S, x = p ∨ x = q) := by
  classical
  obtain ⟨p,hp⟩ := hS
  refine ⟨p,hp,?_⟩
  by_cases h : ∀ x ∈ S, x = p
  · exact Or.inl h
  push Not at h
  obtain ⟨q,hq,hqp⟩ := h
  refine Or.inr ⟨q,hq,hqp.symm,?_⟩
  intro x hx
  by_cases hxp : x = p
  · exact Or.inl hxp
  refine Or.inr ?_
  by_contra hxq
  have hu := hOpp x hx p hp hxp
  have hv := hOpp q hq p hp hqp
  have hw := hOpp x hx q hq hxq
  have hSelf : ‖d x‖⁻¹ • d x = -(‖d x‖⁻¹ • d x) := hw.trans (congrArg Neg.neg (hv.trans hu.symm))
  have hNon : ‖d x‖⁻¹ • d x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (h0 x hx))) (h0 x hx)
  have hDouble : (2:ℝ) • (‖d x‖⁻¹ • d x) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hSelf
  exact (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hNon) hDouble

end
end EMClassification
#print axioms EMClassification.horizon_corner_limiting_pairs_at_most_two
