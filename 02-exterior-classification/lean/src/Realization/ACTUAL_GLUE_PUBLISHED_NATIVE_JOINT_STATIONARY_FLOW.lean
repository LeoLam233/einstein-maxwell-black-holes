import TOD2_REALIZATION_ACTUAL_GLUE_STATIONARY_ACTION_JOINT_SMOOTH_R4
import TOD2_REALIZATION_ACTUAL_GLUE_ALREADY_PUBLISHED_FOUR_AXIS_R3

/-! Use the given ST atlas directly, when the exterior and bands
already have the desired four-dimensional chart model. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 925000
local notation "E" => SpaceTimeModel
variable {X I:Type*} {C:I→Type*}
  [TopologicalSpace X] [ChartedSpace E X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace E (C i)]
  [IsManifold STModel ∞ X] [∀i,IsManifold STModel ∞ (C i)]

theorem original_actual_already_ST_glued_action_jointly_smooth
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (smooth:let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
      IsManifold STModel ∞ (Space e))
    (f:ℝ→X→X) (g:∀i,ℝ→C i→C i)
    (overlap:∀i t c,c∈(e i).source→(e i) (g i t c)=f t (e i c))
    (keep:∀i t c,c∈(e i).source→g i t c∈(e i).source) :
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×X=>f z.1 z.2) →
    (∀i,ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×C i=>g i z.1 z.2)) →
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun z:ℝ×Space e=>gluedStationaryEval e f g z.1 z.2) := by
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let _ : IsManifold STModel ∞ (Space e):=smooth
  change _→_→_
  intro F G x
  rcases x with ⟨t,x|⟨i,⟨c,hc⟩⟩⟩
  · change ContMDiffAt (RModel.prod STModel) STModel ∞
      (fun z:ℝ×Space e=>gluedStationaryEval e f g z.1 z.2) (t,exteriorIncl e x)
    let h:=original_exterior_openEmbedding e
    exact original_glued_flow_jointly_smooth_through_one_actual_installed_chart
      (exteriorIncl e) h f (gluedStationaryEval e f g) F
      (fun y=>Or.inl ⟨y,rfl⟩) (fun _ _=>rfl) t x
  · have T := original_glued_flow_jointly_smooth_through_one_actual_installed_chart
      (collarIncl e i) (original_collar_openEmbedding e i) (g i) (gluedStationaryEval e f g) (G i)
      (fun y=>Or.inr ⟨⟨i,y⟩,rfl⟩)
      (fun t c=>original_glued_stationary_flow_reads_collar e f g overlap keep i t c) t c
    rwa [collarIncl_beyond e i c hc] at T

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_already_ST_glued_action_jointly_smooth
