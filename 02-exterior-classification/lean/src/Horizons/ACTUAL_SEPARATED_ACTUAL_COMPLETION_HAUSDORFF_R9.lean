import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_BRANCH_PAIR_R9
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_PAIR_HAUSDORFF_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

theorem ClassificationInput.original_exterior_actual_separated_completion_is_Hausdorff
    (H : ClassificationInput (M:=M) (S:=S)) :
    T2Space (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) := by
  exact original_physical_exterior_separated_Hausdorff_from_actual_local_pairs H.outside
    (fun _ hp => Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure hp))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_exterior_actual_separated_completion_is_Hausdorff