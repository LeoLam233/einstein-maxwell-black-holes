import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_PHYSICAL_BUFFER_R4
import TOD6_HORIZON_ACTUAL_SEPARATED_REAL_PROJECTION_PROPER_FROM_MODEL_WINDOWS_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.original_exterior_actual_separated_projection_compact_preimage
    (H : ClassificationInput (M:=M) (S:=S)) (K : Set ↥(closure H.outside)) (hK : IsCompact K) :
    IsCompact (originalActualExteriorSeparatedProjection H.outside ⁻¹' K) :=
  original_actual_separated_projection_proper_from_physical_compact_buffers
    H.outside (fun _ hp => H.original_exterior_actual_physical_buffer_at_all_closure hp) K hK

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_exterior_actual_separated_projection_compact_preimage