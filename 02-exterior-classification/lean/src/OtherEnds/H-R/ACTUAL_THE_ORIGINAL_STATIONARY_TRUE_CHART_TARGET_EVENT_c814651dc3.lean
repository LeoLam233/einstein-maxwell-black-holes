import TOD4_ORIGINAL_KILLING_COVECTOR
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_original_physical_Killing_vector_written_in_one_genuine_chart_is_smooth_of_all_orders_on_the_whole_chart_target
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) (hz:z∈(extChartAt STModel p).target):
    ContDiffAt ℝ ∞ (Tod4.writtenGenerator H.flow p) z:=by
  let Q:=H.normWrittenOriginalFlow p
  have reg:ContDiffAt ℝ ∞ Q (0,z):=H.norm_original_written_flow_smooth p hz
  have hp:ContDiffAt ℝ ∞ (fun y:SpaceTimeModel=>((0:ℝ),y)) z:=contDiffAt_const.prodMk contDiffAt_id
  change ContDiffAt ℝ ∞ (normWrittenFlowV Q) z
  exact ((reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z hp
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_physical_Killing_vector_written_in_one_genuine_chart_is_smooth_of_all_orders_on_the_whole_chart_target
