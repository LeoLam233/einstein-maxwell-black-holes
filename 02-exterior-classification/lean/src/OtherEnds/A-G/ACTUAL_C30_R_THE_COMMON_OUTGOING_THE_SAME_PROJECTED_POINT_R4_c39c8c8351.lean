import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_ORIGINAL_EXTERIOR_LIPS_AT_ONE_EVENT_ARE_THE_SAME_SEPARATED_LABEL_WHEN_THEIR_OWN_REPRESENTATIVE_DOC_INTERIORS_ACCUMULATE_IN_COMMON_AT_THAT_EVENT_R3
import TOD6_OTHER_END_ACTUAL_C30R_AN_ACTUAL_APPROACHING_CURVE_IN_THE_CLOSURE_OF_A_SECOND_DOC_GERM_THAT_ENTERS_A_FIRST_OPEN_DIRECTIONAL_REGION_WHERE_ALL_DOC_POINTS_USE_THE_FIRST_GERM_FORCES_COMMON_INTERIOR_ACCUMULATION_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_REGION_OF_POSITIVE_CONTINUED_SPATIAL_GAP_IS_A_TRUE_OPEN_DIRECTIONAL_TEST_NEAR_A_REAL_DOUBLE_EVENT_AND_EVERY_DOC_EVENT_THERE_BELONGS_TO_THE_CHOSEN_ORIGINAL_LABEL_SIDE_R4
import TOD6_OTHER_END_ACTUAL_C30R_A_POSITIVE_MULTIPLE_OF_EITHER_TRUE_CORNER_AXIS_ENTERS_THE_SAME_LABELS_OPEN_SPATIAL_GAP_FOR_EVERY_ORIGINAL_REAL_CURVE_WITH_THAT_INITIAL_TANGENT_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.a_second_label_at_the_same_physical_event_with_a_true_positive_axis_arc_in_its_own_side_closure_is_the_same_actual_separated_label
    [MeasurableSpace M][BorelSpace M][T2Space M]{H:ClassificationInput (M:=M) (S:=S)}
    (l m:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(base:l.point=m.point)
    (D:H.OriginalOneSideCornerJetBox l.point)(ft:FutureTimelike H.g H.timeDirection l.point (chartBackward l.point l.point (D.frame (1,0))))
    (U V:Set M)(ug:l.germ=𝓝[U] l.point)(vg:m.germ=𝓝[V] m.point)(ue:U⊆H.outside)(ve:V⊆H.outside)
    (sr:∀ᶠ q in 𝓝 l.point,let a:=D.frame.symm (extChartAt STModel l.point q-extChartAt STModel l.point l.point)
      q∈U↔D.lowerSpatialContinuation a.2<a.1 ∧ a.1<D.upperSpatialContinuation a.2)
    (b:Bool)(d:ℝ)(pos:0<d)(c:ℝ→M)(c0:c 0=l.point)(md:MDifferentiableAt RModel STModel c 0)
    (side:∀ᶠ t:ℝ in 𝓝[>] 0,c t∈closure V):
    let G:=coordTensor H.g l.point;let z:=extChartAt STModel l.point l.point
    let k:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z
    let n:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z
    chartForward l.point (c 0) (velocity c 0)=d • (if b then k else -n)→l=m:=by
  intro G z k n axis
  obtain ⟨W,wo,test,localSide⟩:=D.the_original_positive_spatial_gap_defines_a_true_open_directional_test_near_the_corner_all_of_whose_actual_DOC_points_are_on_the_selected_exterior_side U sr
  have right:Tendsto c (𝓝[>] 0) (𝓝 l.point):=c0 ▸ (md.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have gap:=D.a_positive_multiple_of_one_of_the_actual_outgoing_corner_axes_selects_its_true_open_spatial_gap_on_every_spacetime_curve_with_that_first_jet ft b d pos c c0 md axis
  have window:∀ᶠ t:ℝ in 𝓝[>] 0,c t∈W:=by
    filter_upwards [gap,right.eventually test] with t a e;exact e.mpr a
  have meets:=a_curve_in_the_closure_of_a_second_open_side_entering_a_region_on_which_all_original_interior_points_belong_to_the_first_side_produces_an_actual_shared_interior_approach l.point U V H.outside W wo ve localSide c right (side.and window)
  exact H.two_actual_exterior_side_germs_at_one_physical_event_agree_when_the_common_original_interior_of_their_own_two_representatives_accumulates_at_that_event l m base U V ug vg meets ue
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.a_second_label_at_the_same_physical_event_with_a_true_positive_axis_arc_in_its_own_side_closure_is_the_same_actual_separated_label
