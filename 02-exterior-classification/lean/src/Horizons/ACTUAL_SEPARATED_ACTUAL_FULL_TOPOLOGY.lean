import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ATLAS_TOPOLOGY_ASSEMBLY
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_COMPLETION_HAUSDORFF_R9
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_COMPACT_PREIMAGE_R5
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.original_exterior_actual_separated_completion_topology
    (H : ClassificationInput (M:=M) (S:=S)) :
    T2Space (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) ∧
    SecondCountableTopology (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) ∧
    (∀ K : Set ↥(closure H.outside), IsCompact K →
      IsCompact (originalActualExteriorSeparatedProjection H.outside ⁻¹' K)) ∧
    Continuous (fun z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) =>
      H.actualSeparatedStationaryHomeomorph z.1 z.2) := by
  let _ := H.hausdorff
  let _ := H.secondCountable
  exact ⟨H.original_exterior_actual_separated_completion_is_Hausdorff,
    H.original_exterior_actual_separated_completion_is_second_countable,
    H.original_exterior_actual_separated_projection_compact_preimage,
    H.original_exterior_actual_separated_stationary_action_is_jointly_continuous⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_exterior_actual_separated_completion_topology