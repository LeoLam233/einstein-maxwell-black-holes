import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_PHYSICAL_DOUBLE_LABEL_OWNS_ONE_ORIGINAL_SIGNED_OUTGOING_AXIS_MARK_WITH_ITS_OPEN_DOC_GERM_GENUINE_TWO_FOOT_CURVES_AND_SAME_SIGNED_MAXIMAL_RAY_EXCLUSION_R4
import TOD6_OTHER_END_ACTUAL_EVERY_ACTUALLY_SELECTED_DOUBLE_HORIZON_LABEL_HAS_ONE_PERSISTENT_PHYSICAL_WINDOW_WITH_ITS_OWN_NATIVE_NULL_FOLIATION_BOX_AND_EXACT_BOTH_SHEET_GATE_R2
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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
theorem the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative
    (H:ClassificationInput (M:=M) (S:=S))(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(fp:l.point∈H.HplusClosed)(fm:l.point∈H.HminusClosed) :
    ∃A:H.ActualDoubleAxisMark l,∃W:Set M,IsOpen W ∧ l.point∈W ∧
      let L:=OriginalExteriorSideGerm.sideWindow W A.side
      IsOpen L ∧ l∈L ∧ ∃F:(closure A.side∩W:Set M)≃ₜL,
        (∀x:L,(F.symm x).val=x.val.point) ∧ (∀w:(closure A.side∩W:Set M),(F w).val.point=w.val ∧ (F w).val.germ=𝓝[A.side] w.val):=by
  obtain ⟨D,ft,W,U,wo,wp,uo,_,us,ug,written,lo,ll,F,back,make⟩:=H.each_original_selected_double_label_owns_one_and_the_same_open_separated_window_with_its_true_closed_side_section_and_its_two_original_native_null_face_inequalities l fp fm
  obtain ⟨C,ck⟩:=D.the_chosen_physical_foot_chart_at_this_original_selected_corner_has_its_own_center_clock_column_equal_to_the_actual_signed_native_null_axis_with_its_original_scale ft true U written
  obtain ⟨B,bk⟩:=D.the_chosen_physical_foot_chart_at_this_original_selected_corner_has_its_own_center_clock_column_equal_to_the_actual_signed_native_null_axis_with_its_original_scale ft false U written
  have cp:C.trueOutgoingClockColumn=chartBackward l.point l.point (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0):=by simpa using ck
  have bm:B.trueOutgoingClockColumn=chartBackward l.point l.point (-(D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)):=by simpa using bk
  let G:=coordTensor H.g l.point;let z:=extChartAt STModel l.point l.point
  let ku:=D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
  let kl:=D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
  have kx:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there
  have uh:D.upperSpatialContinuation∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)):=by simp
  have lh:D.lowerSpatialContinuation∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)):=by simp
  have pu:ku= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z:=(kx _ uh).2.1
  have pl:kl= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z:=(kx _ lh).2.1
  let foot:(b:Bool)→D.ActualPhysicalFootChart b U:=fun b=>match b with | false=>B | true=>C
  refine ⟨{room:=D,side:=U,open_side:=uo,germ:=ug,inside:=us,sideRead:=written,orientation:=ft,foot:=foot,column:=?_},W,wo,wp,lo,ll,F,back,make⟩
  intro b
  cases b
  · change B.trueOutgoingClockColumn=chartBackward l.point l.point (-(-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z))
    rw [bm];exact congrArg (fun v:SpaceTimeModel=>chartBackward l.point l.point (-v)) pl
  · change C.trueOutgoingClockColumn=chartBackward l.point l.point (-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z)
    exact cp.trans (congrArg (chartBackward l.point l.point) pu)
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative
