import TOD6_HORIZON_GENERATOR_ACTUAL_TAIL_LENGTH_WRITTEN_PRODUCT

open Set Filter
open scoped Topology
namespace EMClassification

/-- Only the ambient finite left-limit of the written time coordinate
    is needed. The original lift need not yet have a terminal value. -/
theorem horizon_actual_tail_written_clock_pair_budget
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (s ds r dr τ dτ : ℝ → ℝ) (β dβ : ℝ → B) {a b C : ℝ}
    (hC : 0 ≤ C)
    (hs : ContinuousOn s (Ioo a b)) (hβ : ContinuousOn β (Ioo a b))
    (hr : ContinuousOn r (Ioo a b)) (hτ : ContinuousOn τ (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt s (ds t) t ∧ HasDerivAt β (dβ t) t ∧
      HasDerivAt r (dr t) t ∧ HasDerivAt τ (dτ t) t)
    (hB : ∀ t ∈ Ioo a b, 0 ≤ dτ t ∧ ‖ds t‖ ≤ C*dτ t ∧
      ‖dβ t‖ ≤ C*dτ t ∧ ‖dr t‖ ≤ C*dτ t)
    (hab : a ≤ b) :
    Tendsto τ (𝓝[Ioo a b] b) (𝓝 (τ b)) ∧
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b,
        dist (s u,β u,r u) (s v,β v,r v) ≤ C*|τ u-τ v| := by
  refine ⟨(hτ b ⟨hab,le_rfl⟩).mono Ioo_subset_Icc_self,?_⟩
  have hOne (t₁ : ℝ) (h₁ : t₁ ∈ Ioo a b) (t₂ : ℝ) (h₂ : t₂ ∈ Ioo a b) (hlt : t₁ < t₂) :
      dist (s t₂,β t₂,r t₂) (s t₁,β t₁,r t₁) ≤ C*|τ t₂-τ t₁| := by
    have hSub : Icc t₁ t₂ ⊆ Ioo a b := fun t ht =>
      ⟨h₁.1.trans_le ht.1,ht.2.trans_lt h₂.2⟩
    have h := horizon_actual_tail_length_controls_written_product s ds r dr τ dτ β dβ hlt hC
      (hs.mono hSub) (hβ.mono hSub) (hr.mono hSub) (hτ.mono (hSub.trans Ioo_subset_Icc_self))
      (fun t ht => hD t (hSub (Ioo_subset_Icc_self ht)))
      (fun t ht => hB t (hSub (Ioo_subset_Icc_self ht)))
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  intro u hu v hv
  rcases lt_trichotomy u v with h|he|h
  · rw [dist_comm,abs_sub_comm]
    exact hOne u hu v hv h
  · subst v
    simp
  · exact hOne v hv u hu h

end EMClassification
#print axioms EMClassification.horizon_actual_tail_written_clock_pair_budget