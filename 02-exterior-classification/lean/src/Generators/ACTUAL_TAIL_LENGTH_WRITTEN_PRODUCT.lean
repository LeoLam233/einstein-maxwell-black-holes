import TOD6_HORIZON_GENERATOR_ACTUAL_TERMINAL_CHART_INCREMENTS

open Set
namespace EMClassification

/-- The auxiliary ambient clock controls increments of the single
    lifted path in product coordinates, without equipping that
    max-norm product with a spurious inner product. -/
theorem horizon_actual_tail_length_controls_written_product
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (s ds r dr τ dτ : ℝ → ℝ) (β dβ : ℝ → B) {a b C : ℝ}
    (hab : a < b) (hC : 0 ≤ C)
    (hs : ContinuousOn s (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hτ : ContinuousOn τ (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt s (ds t) t ∧ HasDerivAt β (dβ t) t ∧
      HasDerivAt r (dr t) t ∧ HasDerivAt τ (dτ t) t)
    (hB : ∀ t ∈ Ioo a b, 0 ≤ dτ t ∧ ‖ds t‖ ≤ C*dτ t ∧
      ‖dβ t‖ ≤ C*dτ t ∧ ‖dr t‖ ≤ C*dτ t) :
    dist (s b, β b, r b) (s a, β a, r a) ≤ C*(τ b-τ a) := by
  have hdt (t : ℝ) (ht : t ∈ Ioo a b) := (hD t ht).2.2.2
  have hs' := horizon_generator_inverse_speed_to_actual_increments s ds τ dτ hab hC hs hτ
    (fun t ht => (hD t ht).1) hdt (fun t ht => ⟨(hB t ht).1,(hB t ht).2.1⟩)
  have hβ' := horizon_generator_inverse_speed_to_actual_increments β dβ τ dτ hab hC hβ hτ
    (fun t ht => (hD t ht).2.1) hdt (fun t ht => ⟨(hB t ht).1,(hB t ht).2.2.1⟩)
  have hr' := horizon_generator_inverse_speed_to_actual_increments r dr τ dτ hab hC hr hτ
    (fun t ht => (hD t ht).2.2.1) hdt (fun t ht => ⟨(hB t ht).1,(hB t ht).2.2.2⟩)
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le hs' (max_le hβ' hr')

end EMClassification
#print axioms EMClassification.horizon_actual_tail_length_controls_written_product