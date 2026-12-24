import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW
import TOD6_HORIZON_ACTUAL_SEPARATED_ORIGINAL_STATIONARY_JOINT_PHYSICAL_R4
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.original_exterior_actual_separated_completion_is_second_countable
    [SecondCountableTopology M] (H : ClassificationInput (M:=M) (S:=S)) :
    SecondCountableTopology (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :=
  original_actual_model_windows_global_second_countable H.outside
    (fun _ hp => H.original_exterior_actual_atlas_window_at_all_closure hp)

theorem ClassificationInput.original_exterior_actual_separated_stationary_action_is_jointly_continuous
    (H : ClassificationInput (M:=M) (S:=S)) :
    Continuous (fun z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) =>
      H.actualSeparatedStationaryHomeomorph z.1 z.2) := by
  apply H.original_actual_separated_stationary_joint_from_same_ambient_windows
  intro l
  obtain ⟨D⟩ := H.original_exterior_actual_atlas_window_at_all_closure
    (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
  exact original_actual_persistent_windows_per_label_for_joint H.outside l D.U D.V D.W
    D.openU D.center D.pairing

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_exterior_actual_separated_completion_is_second_countable
#print axioms EMClassification.ClassificationInput.original_exterior_actual_separated_stationary_action_is_jointly_continuous