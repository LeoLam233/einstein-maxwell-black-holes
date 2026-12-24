import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POSITIVE_COMPACT_MARGIN_R2

/-! Openness of positive functions in the actual full Hölder
space uses only its sup-norm projection and compactness. The
parameter and graph spaces are deliberately not unfolded. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {X E : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [TopologicalSpace E]

theorem actualFilling_same_compact_Holder_positive_open_of_continuous
    (α : ℝ) (F : E→actualGraphHolderSubmodule X α) (z : E) (Fc : ContinuousAt F z)
    (p : ∀ x,0<(F z).val.1 x) :
    ∀ᶠ v in 𝓝 z,∀ x,0<(F v).val.1 x := by
  obtain ⟨d,M,η,d₀,η₀,H⟩ := actualFilling_positive_Holder_on_same_compact_core_supplies_box α (F z) p
  exact (actualFilling_physical_pressure_margin_survives_parameter_jet α d M η η₀ F z Fc H).mono
    (fun _ W x=>d₀.trans (W x).1)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_compact_Holder_positive_open_of_continuous
