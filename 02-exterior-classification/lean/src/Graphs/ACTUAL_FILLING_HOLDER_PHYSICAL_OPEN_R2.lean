import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_PHYSICAL_PRESSURE

/-! A true positive pressure margin is open in the same
Hölder norm. This is the step needed to restrict the compact
superposition back to the original spacelike graph equation. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem actualFilling_physical_pressure_margin_open_at_same_height
    (α d M η : ℝ) (η₀ : 0<η)
    (u : actualGraphHolderSubmodule X α)
    (H : ∀ x,d+η≤u.val.1 x ∧ u.val.1 x≤M-η) :
    ∀ᶠ v in 𝓝 u,∀ x,v.val.1 x∈Ioo d M := by
  filter_upwards [ball_mem_nhds u η₀] with v hv
  intro x
  have h : ‖v-u‖<η := by
    have q : dist v u<η := hv
    change dist (v.val : ActualGraphHolderPairAmbient X) u.val<η at q
    change ‖(v.val : ActualGraphHolderPairAmbient X)-u.val‖<η
    simpa only [dist_eq_norm] using q
  have q := actualGraphHolder_carries_same_value_bound α (v-u) x
  change |v.val.1 x-u.val.1 x|≤‖v-u‖ at q
  have F := abs_lt.mp (q.trans_lt h)
  exact ⟨by linarith only [F.1,(H x).1],by linarith only [F.2,(H x).2]⟩

theorem actualFilling_physical_pressure_margin_survives_parameter_jet
    {E : Type*} [TopologicalSpace E] (α d M η : ℝ) (η₀ : 0<η)
    (P : E→actualGraphHolderSubmodule X α) (u : E) (PC : ContinuousAt P u)
    (H : ∀ x,d+η≤(P u).val.1 x ∧ (P u).val.1 x≤M-η) :
    ∀ᶠ v in 𝓝 u,∀ x,(P v).val.1 x∈Ioo d M :=
  PC.tendsto.eventually (actualFilling_physical_pressure_margin_open_at_same_height α d M η η₀ (P u) H)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_pressure_margin_open_at_same_height
#print axioms EMClassification.Tod4.actualFilling_physical_pressure_margin_survives_parameter_jet
