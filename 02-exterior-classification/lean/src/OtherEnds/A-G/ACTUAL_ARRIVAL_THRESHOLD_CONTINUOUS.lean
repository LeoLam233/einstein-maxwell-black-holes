import TOD6_OTHER_END_OPEN_ARRIVAL_EXACT_INFIMUM
open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- Open chronological threshold sets and closed causal threshold
sets make the same original arrival function continuous. -/
theorem other_end_actual_arrival_continuous_from_both_thresholds
    (A C : ℝ → Set X) (a : X → ℝ)
    (ho : ∀ t, IsOpen (A t)) (hc : ∀ t, IsClosed (C t))
    (hA : ∀ t x, x ∈ A t ↔ a x < t)
    (hC : ∀ t x, x ∈ C t ↔ a x ≤ t) : Continuous a := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hUpper : x ∈ A (a x+ε) := (hA _ x).mpr (lt_add_of_pos_right _ hε)
  have hLower : x ∈ (C (a x-ε))ᶜ := by
    intro hx
    have hh := (hC _ x).mp hx
    linarith
  filter_upwards [(ho _).mem_nhds hUpper,(hc _).isOpen_compl.mem_nhds hLower] with y hyA hyC
  have hhi := (hA _ y).mp hyA
  have hlo : a x-ε < a y := lt_of_not_ge (fun h => hyC ((hC _ y).mpr h))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end EMClassification
#print axioms EMClassification.other_end_actual_arrival_continuous_from_both_thresholds