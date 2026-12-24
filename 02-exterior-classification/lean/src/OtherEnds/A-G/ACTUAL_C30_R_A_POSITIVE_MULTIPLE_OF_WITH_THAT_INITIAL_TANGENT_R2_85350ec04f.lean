import TOD6_OTHER_END_ACTUAL_C30R_THE_TWO_FULL_HEIGHT_JETS_FORCE_ANY_TRUE_DIFFERENTIABLE_CURVE_WITH_THE_OUTGOING_TANGENT_TO_ENTER_BOTH_THE_POSITIVE_GAP_AND_ITS_OWN_STRICT_HALF_RELATIVE_TO_THE_MIDPOINT_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_TWO_OUTGOING_NULL_VELOCITIES_AT_A_TRUE_SELECTED_CORNER_OWN_OPPOSITE_MIDPOINT_DERIVATIVES_ON_THE_VERY_SAME_PHYSICAL_CHART_R2
import TOD6_OTHER_END_ACTUAL_BOTH_ACTUAL_SPATIAL_NULL_AXES_HAVE_POSITIVE_FIRST_DERIVATIVE_OF_THE_SAME_CORNER_GAP_AT_THE_ORIGINAL_INTERSECTION_AND_A_COMMON_SMOOTH_FIELD_GERM_R3
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.a_positive_multiple_of_one_of_the_actual_outgoing_corner_axes_selects_its_true_open_spatial_gap_on_every_spacetime_curve_with_that_first_jet
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)
    (ft:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))(b:Bool)(h:ℝ)(hp:0<h)
    (c:ℝ→M)(c0:c 0=p)(md:MDifferentiableAt RModel STModel c 0):
    let e:=extChartAt STModel p;let z:=e p;let G:=coordTensor H.g p;let u:=D.upperSpatialContinuation;let l:=D.lowerSpatialContinuation
    let k:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ u 0)) z
    let n:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ l 0)) z
    chartForward p (c 0) (velocity c 0)=h • (if b then k else -n)→
      ∀ᶠ r:ℝ in 𝓝[>] 0,0<D.actualContinuationGap (D.frame.symm (e (c r)-z)).2:=by
  intro e z G u l k n hv
  let K:=if b then k else -n
  let X:=fun r:ℝ=>(D.frame.symm (e (c r)-z)).2
  let A:=ContinuousLinearMap.snd ℝ ℝ SpaceModel ∘L D.frame.symm.toContinuousLinearMap
  have x0:X 0=0:=by simp only [X,c0,z,sub_self,map_zero];rfl
  have hold: c 0∈e.source:=c0.symm ▸ mem_extChartAt_source (I:=STModel) p
  have read:HasDerivAt (e∘c) (h • K) 0:=hv ▸ (chronologyActualForwardChartJet c p 0 md hold).1
  have der:HasDerivAt X (A (h • K)) 0:=A.hasFDerivAt.comp_hasDerivAt 0 (read.sub_const z)
  have ud: DifferentiableAt ℝ u 0:=(D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds u (by simp [u])).1.differentiableAt (by simp)
  have ld: DifferentiableAt ℝ l 0:=(D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ.self_of_nhds l (by simp [l])).1.differentiableAt (by simp)
  have native:=D.the_actual_written_outgoing_axis_has_strictly_positive_gap_speed_and_the_exact_upper_or_lower_native_graph_speed ft b
  let q:=D.actualContinuationGap
  have at0:=D.both_original_outward_sheet_fields_own_a_strict_nonzero_first_derivative_of_the_same_corner_gap_and_are_smooth_on_one_true_spatial_germ ft
  have dq:fderiv ℝ q 0=fderiv ℝ u 0-fderiv ℝ l 0:=(ud.hasFDerivAt.sub ld.hasFDerivAt).fderiv
  have nd:DifferentiableAt ℝ q (X 0):=x0.symm ▸ (at0.2.1.differentiableAt (by simp))
  have comp:HasDerivAt (q∘X) (fderiv ℝ q 0 (A (h • K))) 0:=by simpa only [x0] using nd.hasFDerivAt.comp_hasDerivAt 0 der
  have first:0<fderiv ℝ q 0 (A K):=by rw [dq];exact native.1
  apply positive_real_derivative_through_zero_is_strictly_positive_on_an_entire_right_germ (q∘X) comp
  · change q (X 0)=0;rw [x0];exact at0.1
  · rw [map_smul,map_smul,smul_eq_mul];exact mul_pos hp first
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.a_positive_multiple_of_one_of_the_actual_outgoing_corner_axes_selects_its_true_open_spatial_gap_on_every_spacetime_curve_with_that_first_jet
