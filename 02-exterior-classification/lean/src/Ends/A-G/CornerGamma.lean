import C30RSeatEndsCornerNormalModel
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_CORNER_LIPS_HAVE_ONE_INTRINSIC_POSITIVE_DEFINITE_ANGULAR_METRIC_THROUGHOUT_A_FIXED_NATIVE_OPEN_ANGLE_ROOM_R6
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
set_option backward.isDefEq.respectTransparency false

theorem in_each_true_material_corner_the_written_angular_block_is_the_positive_original_lip_metric
    {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l):
    let p:=l.point;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let Q:=A.room.actualAngularLipImmersion;let J:=e∘Q
    ∀ᶠ y:Y in 𝓝 0,(∀u v:Y,chartB (coordTensor H.g p) (J y) (fderiv ℝ J y u) (fderiv ℝ J y v)=A.room.actualAngularLipMetric y u v) ∧
       ∀u:Y,u≠0→0<chartB (coordTensor H.g p) (J y) (fderiv ℝ J y u) (fderiv ℝ J y u) := by
  intro p e Y Q J
  obtain ⟨r,rp,positive⟩:=A.room.the_same_native_screen_metric_read_from_the_genuine_corner_immersion_is_positive_definite_in_all_directions_on_one_full_open_ball_of_original_angles
  filter_upwards [Metric.ball_mem_nhds (0:Y) rp,A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood,
    A.room.the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ.1] with y hy frame smooth
  let I:=𝓘(ℝ,Y)
  have src:Q y∈e.source:=frame.1
  have ec:ContMDiffAt STModel STModel ∞ e (Q y):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
  have cols(u:Y):fderiv ℝ J y u=chartForward p (Q y) (mfderiv I STModel Q y u):=by
    have h:=mfderiv_comp_apply y (ec.mdifferentiableAt (by simp)) (smooth.mdifferentiableAt (by simp)) u
    rw [mfderiv_eq_fderiv] at h
    exact h
  have phys(u w:Y):chartB (coordTensor H.g p) (J y) (fderiv ℝ J y u) (fderiv ℝ J y w)=A.room.actualAngularLipMetric y u w:=by
    change chartB (coordTensor H.g p) (e (Q y)) _ _=H.g (Q y) (mfderiv I STModel Q y u) (mfderiv I STModel Q y w)
    rw [chartB_read_at_source _ p (Q y) src,cols u,cols w,chartBackward_forward p (Q y) src,chartBackward_forward p (Q y) src]
  exact ⟨phys,fun u nu=>lt_of_lt_of_eq (positive y hy u nu) (phys u u).symm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.in_each_true_material_corner_the_written_angular_block_is_the_positive_original_lip_metric
