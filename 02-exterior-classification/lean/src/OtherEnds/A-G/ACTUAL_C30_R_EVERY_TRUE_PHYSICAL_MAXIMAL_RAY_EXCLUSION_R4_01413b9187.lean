import TOD6_OTHER_END_ACTUAL_C30R_THE_TWO_NATIVE_FOOT_CHARTS_CAN_BE_CHOSEN_WITH_THEIR_ORIGINAL_KERNEL_COLUMNS_EXACTLY_EQUAL_TO_THE_NORMALIZED_UPPER_AND_LOWER_NULL_NORMALS_R2
import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
import TOD6_OTHER_END_ACTUAL_SELECTED_LABEL_EXACT_SIGNED_FUNCTIONS_AND_PREDICATE
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SELECTED_CORNER_PAYS_ONE_COMPLETE_PHYSICAL_FOOT_CHART_OF_EACH_TRUE_CLOSED_HORIZON_FROM_ITS_OWN_SIGNED_SIDE_AND_NO_EXTRA_GAUGE_R4
import TOD6_OTHER_END_ACTUAL_C30R_EACH_REGISTERED_ORIGINAL_CORNER_FOOT_CHART_OWNS_THE_NONZERO_ACTUAL_NULL_RAY_AND_VELOCITY_OF_ITS_OUTGOING_CLOCK_R2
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
structure ActualDoubleAxisMark (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) where
  room:H.OriginalOneSideCornerJetBox l.point
  side:Set M
  open_side:IsOpen side
  germ:l.germ=𝓝[side] l.point
  inside:side⊆H.outside
  sideRead:∀ᶠ q in 𝓝 l.point,let a:=room.frame.symm (extChartAt STModel l.point q-extChartAt STModel l.point l.point)
    q∈side↔room.lowerSpatialContinuation a.2<a.1 ∧ a.1<room.upperSpatialContinuation a.2
  orientation:FutureTimelike H.g H.timeDirection l.point (chartBackward l.point l.point (room.frame (1,0)))
  foot : (b : Bool) → room.ActualPhysicalFootChart b side
  column:∀b:Bool,let G:=coordTensor H.g l.point;let z:=extChartAt STModel l.point l.point
    let k:= -chartGradient G (originalCornerAmbientConormal room.frame (fderiv ℝ room.upperSpatialContinuation 0)) z
    let n:= -chartGradient G (originalCornerAmbientConormal room.frame (fderiv ℝ room.lowerSpatialContinuation 0)) z
    (foot b).trueOutgoingClockColumn=chartBackward l.point l.point (if b then k else -n)

theorem both_genuine_normalized_axes_at_each_actual_separated_double_corner_own_their_original_positive_interior_side_and_canonical_physical_columns
    (H:ClassificationInput (M:=M) (S:=S))(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(fp:l.point∈H.HplusClosed)(fm:l.point∈H.HminusClosed):Nonempty (H.ActualDoubleAxisMark l):=by
  obtain ⟨D,ft,U,f,g,uo,uc,us,ug,_,F,G,_,_,_,_,_,_,sign⟩:=other_end_actual_selected_corner_keeps_original_side_predicate_and_exact_signed_heights H l fp fm
  have written:∀ᶠ q in 𝓝 l.point,let z:=D.frame.symm (extChartAt STModel l.point q-extChartAt STModel l.point l.point)
    q∈U ↔ D.lowerSpatialContinuation z.2<z.1 ∧ z.1<D.upperSpatialContinuation z.2:=by
    filter_upwards [sign] with q eq
    rw [eq,F,G]
    exact and_congr sub_pos sub_pos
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
  refine ⟨{room:=D,side:=U,open_side:=uo,germ:=ug,inside:=us,sideRead:=written,orientation:=ft,foot:=foot,column:=?_}⟩
  intro b
  cases b
  · change B.trueOutgoingClockColumn=chartBackward l.point l.point (-(-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z))
    rw [bm];exact congrArg (fun v:SpaceTimeModel=>chartBackward l.point l.point (-v)) pl
  · change C.trueOutgoingClockColumn=chartBackward l.point l.point (-chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z)
    exact cp.trans (congrArg (chartBackward l.point l.point) pu)
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.both_genuine_normalized_axes_at_each_actual_separated_double_corner_own_their_original_positive_interior_side_and_canonical_physical_columns
