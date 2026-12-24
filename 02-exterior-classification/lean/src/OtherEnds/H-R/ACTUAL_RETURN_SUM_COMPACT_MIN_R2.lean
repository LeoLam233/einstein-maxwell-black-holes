import TOD6_OTHER_END_ACTUAL_DOUBLE_ARRIVAL_COMPACT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- A positive return-time sum takes its minimum on the same closed
plane section: its sublevel is closed in a true compact joint sublevel. -/
theorem other_end_actual_return_sum_has_minimum_on_closed_section
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) (K : Set X)
    (hK : IsClosed K) (hN : K.Nonempty)
    (hPos : ∀ x ∈ K, 0 ≤ a x ∧ 0 ≤ b x)
    (hC : ∀ t, IsCompact {x : X | a x ≤ t ∧ b x ≤ t}) :
    ∃ p ∈ K, ∀ q ∈ K, a p+b p ≤ a q+b q := by
  obtain ⟨p₀,hp₀⟩ := hN
  let m := a p₀+b p₀
  let S := K ∩ {x : X | a x+b x ≤ m}
  have hS : IsClosed S := hK.inter (isClosed_le (ha.add hb) continuous_const)
  have hSub : S ⊆ {x : X | a x ≤ m ∧ b x ≤ m} := by
    intro x hx
    have hSx : a x+b x ≤ m := hx.2
    exact ⟨le_trans (le_add_of_nonneg_right (hPos x hx.1).2) hSx,
      le_trans (le_add_of_nonneg_left (hPos x hx.1).1) hSx⟩
  have hComp : IsCompact S := (hC m).of_isClosed_subset hS hSub
  have hp₀' : p₀ ∈ S := ⟨hp₀,show a p₀+b p₀ ≤ m from le_rfl⟩
  obtain ⟨p,hp,hMin⟩ := hComp.exists_isMinOn ⟨p₀,hp₀'⟩ (ha.add hb).continuousOn
  refine ⟨p,hp.1,fun q hq => ?_⟩
  by_cases hqm : a q+b q ≤ m
  · exact hMin ⟨hq,hqm⟩
  · exact (show a p+b p ≤ m from hp.2).trans (le_of_not_ge hqm)

end
end EMClassification
#print axioms EMClassification.other_end_actual_return_sum_has_minimum_on_closed_section

