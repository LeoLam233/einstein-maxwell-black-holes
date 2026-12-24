import TOD2_FORWARD_KN_ACTUAL_BOTH_GENUINE_SHEETS_OF_EACH_GIVEN_SELECTED_CORNER_HAVE_ZERO_ORIGINAL_MAXWELL_CONTRACTION_ON_ALL_ACTUAL_TANGENTS_ACROSS_THEIR_REAL_POSITIVE_WINDOW_M104
import TOD6_OTHER_END_ACTUAL_AT_THE_SHARED_REAL_CORNER_ITSELF_BOTH_ORIGINAL_SHEET_PARAMETRIZATIONS_READ_THE_TRUE_NULL_VELOCITY_OF_THEIR_SPATIAL_AXES_IN_THE_SAME_AMBIENT_SPACETIME_CHART
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GERM_SUPPORT
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_PASS_TO_LIP
import integration_tod3.StationaryActualGenericChartMetric
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H:ClassificationInput (M:=M) (S:=S)} {p:M}

theorem kn_actual_the_Faraday_form_of_the_original_classification_input_has_both_zero_mixed_rows_in_the_two_physical_null_axes_and_every_tangent_of_the_identical_actual_selected_bifurcation_face
    (D:H.OriginalOneSideCornerJetBox p) (dual:Bool) (sgn:ℝ):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p
    let z:=e p
    let J:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),
      ∀u:V,chartB (knActualOriginalFiniteChartMaxwellRead (coordTensor H.g p) (coordTensor H.F p) dual sgn) z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ J 0 u)=0:=by
  intro V e z J h sel
  let X:=D.nativeCornerSheetEvent h
  let A:=D.nativeSpatialNullAxis h
  let F:=knActualOriginalFiniteChartMaxwellRead (coordTensor H.g p) (coordTensor H.F p) dual sgn
  have spec:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there h sel
  have x0:X 0=z:=spec.1
  have nd:fderiv ℝ X 0 (A 0)=D.nativeCornerSheetNullAxis h 0:=spec.2.2.2.2
  obtain ⟨hs,asmooth⟩:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds h sel
  have xs:ContDiffAt ℝ ∞ X (0:SpaceModel):=contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp 0 (hs.prodMk contDiffAt_id))
  have fd:ContinuousAt (fderiv ℝ X) (0:SpaceModel):=(xs.fderiv_right (m:=0) (by simp)).continuousAt
  have smoothF:∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) e.target:=by
    cases dual with
    | false => exact actualWrittenMetric_coefficient_contDiffOn H.F H.F_smooth p
    | true => exact norm_actual_written_fixed_Hodge_coefficients_CTop_on e.target (coordTensor H.g p) (coordTensor H.F p) sgn (actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p) (actualWrittenMetric_coefficient_contDiffOn H.F H.F_smooth p) (fun y hy=>actualWritten_lorentz_det_negative H.g H.lorentz p hy)
  have fs:ContDiffAt ℝ ∞ (chartB F) z:=
    ((Tod3.StationaryRicci.actual_chartMetricCLM_smooth F e.target smoothF) z (e.map_source (mem_extChartAt_source p))).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source (mem_extChartAt_source p)))
  have zero(v:SpaceModel):chartB F z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ X 0 v)=0:=by
    let P:=fun y:SpaceModel=>chartB F (X y) (fderiv ℝ X y (A y)) (fderiv ℝ X y v)
    have fc:ContinuousAt (chartB F) (X 0):=x0.symm ▸ fs.continuousAt
    have pc:ContinuousAt P 0:=((fc.comp xs.continuousAt).clm_apply (fd.clm_apply asmooth.continuousAt)).clm_apply (fd.clm_apply continuousAt_const)
    have Hside(y:SpaceModel) (hy:y∈D.physicalSpatialJetWindow):P y=0:=by
      obtain ⟨_,_,_,dy⟩:=D.inside_its_actual_selected_open_side_both_physical_horizon_graphs_have_nonzero_null_axes_and_their_native_spatial_flows_have_the_exact_ambient_tangent y hy h sel
      change chartB F (X y) (fderiv ℝ X y (A y)) (fderiv ℝ X y v)=0
      rw [show fderiv ℝ X y (A y)=D.nativeCornerSheetNullAxis h y from dy]
      exact D.kn_actual_each_original_sheet_in_one_true_positive_outer_corner_chamber_annihilates_its_own_native_null_axis_in_the_same_physical_Faraday_form_against_all_spatial_parameters y hy dual sgn h sel v
    have answer:P 0=0:=horizon_corner_exact_hessian_pass_to_selected_lip D.physicalSpatialJetWindow 0 D.zero_mem_closure_physical_spatial_jet_window P (fun _=>()) (fun _=>0) pc continuousAt_const continuousAt_const Hside
    change chartB F (X 0) (fderiv ℝ X 0 (A 0)) (fderiv ℝ X 0 v)=0 at answer
    rwa [x0,nd] at answer
  have sp:DifferentiableAt ℝ D.spatialActualLip 0:=D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds.1.differentiableAt (by simp)
  have comp:J=ᶠ[𝓝 (0:V)](X∘D.spatialActualLip):=by
    filter_upwards [D.physical_time_lip_eventually_reads_both_original_continuations] with y hy
    have t:D.timeActualLip y=h (D.spatialActualLip y):=by
      rcases Set.mem_insert_iff.mp sel with u|u
      · rw [u];exact hy.1
      · rw [Set.mem_singleton_iff.mp u];exact hy.2
    change z+D.frame (D.timeActualLip y,D.spatialActualLip y)=z+D.frame (h (D.spatialActualLip y),D.spatialActualLip y)
    rw [t]
  have ds:DifferentiableAt ℝ X (D.spatialActualLip 0):=D.spatialActualLip_zero.symm ▸ xs.differentiableAt (by simp)
  have eq:fderiv ℝ J 0=fderiv ℝ (X∘D.spatialActualLip) 0:=comp.fderiv_eq
  rw [fderiv_comp 0 ds sp,D.spatialActualLip_zero] at eq
  intro u
  have ju:fderiv ℝ J 0 u=fderiv ℝ X 0 (fderiv ℝ D.spatialActualLip 0 u):=congrArg (fun K:V→L[ℝ]SpaceTimeModel=>K u) eq
  rw [ju]
  exact zero _
end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.kn_actual_the_Faraday_form_of_the_original_classification_input_has_both_zero_mixed_rows_in_the_two_physical_null_axes_and_every_tangent_of_the_identical_actual_selected_bifurcation_face
