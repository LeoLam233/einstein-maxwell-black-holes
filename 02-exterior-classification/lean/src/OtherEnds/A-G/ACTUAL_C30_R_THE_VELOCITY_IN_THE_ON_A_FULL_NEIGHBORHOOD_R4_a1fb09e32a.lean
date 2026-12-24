import TOD6_OTHER_END_ACTUAL_C30R_THE_SCALAR_NONAFFINITY_OF_THE_TRUE_NATIVE_GENERATOR_IS_SMOOTH_IN_ALL_THREE_HORIZON_VARIABLES_FROM_ITS_OWN_SMOOTH_SPACETIME_ROOM_AND_PHYSICAL_METRIC_R8
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_ORDINARY_HORIZON_EVENT_HAS_ITS_OWN_SMOOTH_PHYSICAL_NONAFFINITY_ON_ONE_FIXED_OPEN_NULL_ROOM_AND_NO_UNKNOWN_AFFINE_CLOCK_IS_REQUIRED_R10
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_STATIONARY_MOTION_OF_AN_ARBITRARY_CONTINUOUS_FINITE_SECTION_WITH_ITS_TRUE_INVERSE_ANGULAR_RELABEL_HAS_ZERO_TRANSVERSE_DRIFT_IN_THE_ORIGINAL_ORDINARY_BOX_R3
import RAY_ACTUAL_PHASE_JET_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open ClassificationInput
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem OriginalNormalizedSmoothNullLeafRoom.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    let D:=OriginalOneSheetWidePlane;let _e:=extChartAt STModel p;let j:=fun v:D=>A.trueAffineExtendedRoom (v,0)
    ∀ᶠ v:D in 𝓝 0,phaseOut p (j v,fderiv ℝ j v (1,0))=
      (A.actualTimeAngleSweep v,velocity (fun t:ℝ=>A.actualTimeAngleSweep (t,v.2)) v.1):=by
  intro D e j
  let L:=fun v:D=>(v,(0:ℝ))
  have lt:Tendsto L (𝓝 0) (𝓝 (0:D×ℝ)):=(continuous_id.prodMk continuous_const).tendsto (0:D)
  have shape:=lt.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
  have reg:=A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord
  filter_upwards [shape,reg] with v h r
  let J:=A.actualTimeAngleSweep
  have source:J v∈e.source:=h.2.1
  have c:velocity (fun t:ℝ=>J (t,v.2)) v.1=mfderiv 𝓘(ℝ,D) STModel J v (1,0):=
    the_native_first_clock_column_of_an_original_time_and_angle_parametrized_null_sheet_is_its_genuine_fixed_angle_spacetime_velocity J v.1 v.2 (r.1.mdifferentiableAt (by simp))
  have ed:MDifferentiableAt STModel STModel e (J v):=
    (contMDiffAt_extChartAt' (n:=∞) (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using source)).mdifferentiableAt (by simp)
  have eq:fderiv ℝ j v (1,0)=chartForward p (J v) (velocity (fun t:ℝ=>J (t,v.2)) v.1):=by
    rw [c]
    change fderiv ℝ (e ∘ J) v (1,0)=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp v ed (r.1.mdifferentiableAt (by simp))];rfl
  rw [eq]
  exact phaseOut_in p (z:=(J v,velocity (fun t:ℝ=>J (t,v.2)) v.1)) source
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room
