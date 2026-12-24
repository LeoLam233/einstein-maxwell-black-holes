import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_CHART_ATLAS_WINDOW_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TWO_CHARTS_ATLAS_WINDOW
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_H_SHARED_LABEL_JET_BOXES_R3
open Set Filter Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.original_closed_horizon_intersection_has_actual_atlas_window
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hP : p ∈ H.HplusClosed) (hQ : p ∈ H.HminusClosed) (hCl : p ∈ closure H.outside) :
    Nonempty (OriginalPersistentExteriorModelWindow H.outside p) := by
  obtain ⟨B,U,hFU,hPU,hQU,hn,ho|⟨D,hFD,hPD,hQD,he⟩⟩ :=
    H.original_corner_shared_actual_jet_boxes_with_nonzero_axis hP hQ hCl
  · apply U.original_corner_actual_one_sided_projection_has_atlas_window
    filter_upwards [ho,ball_mem_nhds (0:SpaceModel) B.R_pos] with x hx hball hgap
    rw [hPU,hQU] at hgap ⊢
    exact hx hball hgap
  · exact U.original_corner_actual_two_sided_projection_has_atlas_window D
      (hFU.trans hFD.symm) he (hPD.trans hPU.symm) (hQD.trans hQU.symm) hn

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_closed_horizon_intersection_has_actual_atlas_window