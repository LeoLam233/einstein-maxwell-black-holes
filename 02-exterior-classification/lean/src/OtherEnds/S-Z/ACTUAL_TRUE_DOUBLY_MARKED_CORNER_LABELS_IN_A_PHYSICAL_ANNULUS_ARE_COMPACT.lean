import TOD6_OTHER_END_ACTUAL_SAME_BOUNDARY_CARRIER_CLOSED_MARKED_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- Compact collar of the specifically retained, doubly incident true
corner labels in a bounded annulus. The continuous coordinate readback
and the label belong to the same marked end and original cut component. -/
theorem other_end_actual_annular_retained_original_double_horizon_carrier_is_compact
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (r R : ℝ) (hr : E.R₀<r) :
    let K := H.otherEndActualBoundaryCarrier E x₀ r R ∩
      {l : X | l.point ∈ H.HplusClosed ∧ l.point ∈ H.HminusClosed}
    IsCompact K ∧ ∃ G : X → SpaceModel, ContinuousOn G K ∧
      ∀ l ∈ K, r ≤ ‖G l‖ ∧ ‖G l‖ ≤ R ∧ l.point=E.ι (G l) := by
  intro K
  obtain ⟨hCl,G,hG,hS⟩ := H.other_end_actual_same_component_boundary_carrier_closed_marked
    E x₀ r R hr H.actualOutside_isOpen
  have hP : IsClosed H.HplusClosed := isClosed_frontier
  have hM : IsClosed H.HminusClosed := isClosed_frontier
  have hBoth : IsClosed {l : X | l.point ∈ H.HplusClosed ∧ l.point ∈ H.HminusClosed} :=
    (hP.inter hM).preimage OriginalExteriorSideGerm.point_continuous
  have hA := H.other_end_actual_original_labels_over_closed_annulus_compact E r R hr
  have hK : IsClosed K := hCl.inter hBoth
  refine ⟨hA.of_isClosed_subset hK (fun _ hl => hl.1.1.1),
    G,hG.mono (fun _ hl => hl.1),?_⟩
  exact fun l hl => hS l hl.1

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_annular_retained_original_double_horizon_carrier_is_compact
