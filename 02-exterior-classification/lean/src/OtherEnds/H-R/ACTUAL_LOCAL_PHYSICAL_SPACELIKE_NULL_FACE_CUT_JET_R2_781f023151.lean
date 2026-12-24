import TOD6_OTHER_END_ACTUAL_THE_GENUINE_OLD_SPACELIKE_CUT_THROUGH_A_TRUE_SELECTED_DOUBLE_HORIZON_CORNER_HAS_ONE_ACTUAL_DEFINING_FUNCTION_WITH_OPPOSITE_STRICT_CLOCK_DERIVATIVES_ON_ITS_TWO_OUTWARD_NULL_AXES_R2
import TOD6_OTHER_END_ACTUAL_AT_THE_SHARED_REAL_CORNER_ITSELF_BOTH_ORIGINAL_SHEET_PARAMETRIZATIONS_READ_THE_TRUE_NULL_VELOCITY_OF_THEIR_SPATIAL_AXES_IN_THE_SAME_AMBIENT_SPACETIME_CHART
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.any_actual_side_specific_cut_with_a_spacelike_physical_defining_kernel_has_its_own_normalized_defining_function_reading_one_on_the_upper_null_and_strictly_negative_on_the_lower_outgoing_null_without_an_orientation_input
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (K:Set M) (ρ:SpaceTimeModel→ℝ)
    (rz:ρ (extChartAt STModel p p)=0) (sm:ContDiffAt ℝ ∞ ρ (extChartAt STModel p p))
    (sp:∀w:SpaceTimeModel,w≠0→fderiv ℝ ρ (extChartAt STModel p p) w=0→0<chartB (coordTensor H.g p) (extChartAt STModel p p) w w)
    (real:∀ᶠ w in 𝓝 (extChartAt STModel p p),ρ w=0↔(extChartAt STModel p).symm w∈K):
    let z:=extChartAt STModel p p
    ∃θ:SpaceTimeModel→ℝ,θ z=0 ∧ ContDiffAt ℝ ∞ θ z ∧
      fderiv ℝ θ z (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0)=1 ∧ fderiv ℝ θ z (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0 ∧
      (∀w:SpaceTimeModel,w≠0→fderiv ℝ θ z w=0→0<chartB (coordTensor H.g p) z w w) ∧
      ∀ᶠ w in 𝓝 z,θ w=0↔(extChartAt STModel p).symm w∈K:=by
  intro z
  let G:=coordTensor H.g p
  let L:=chartB G z
  let u:=D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0
  let v:=D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0
  have uData:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there D.upperSpatialContinuation (by simp)
  have vData:=D.both_original_sheet_events_at_the_common_lip_have_the_same_center_and_their_spatial_generator_derivatives_are_the_actual_nonzero_physical_null_axis_columns_there D.lowerSpatialContinuation (by simp)
  have cross:L v u<0:=by
    change chartB G z (D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0) (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0)<0
    rw [uData.2.1,vData.2.1];exact (D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection future).1
  let c:=fderiv ℝ ρ z u
  have nz:c≠0:=by
    intro eq
    exact (sp u uData.2.2.1 eq).ne' uData.2.2.2.1
  let θ:SpaceTimeModel→ℝ:=c⁻¹ • ρ
  have j:fderiv ℝ θ z=c⁻¹ • fderiv ℝ ρ z:=fderiv_const_smul (sm.differentiableAt (by simp)) _
  have one:fderiv ℝ θ z u=1:=by rw [j,smul_apply,smul_eq_mul];exact inv_mul_cancel₀ nz
  have positive(w:SpaceTimeModel)(wN:w≠0)(wK:fderiv ℝ θ z w=0):0<L w w:=by
    rw [j,smul_apply,smul_eq_mul] at wK
    exact sp w wN ((mul_eq_zero.mp wK).resolve_left (inv_ne_zero nz))
  have signs:=a_covector_positive_on_one_actual_future_null_axis_and_with_spacelike_kernel_reads_both_distinct_future_axes_with_the_same_strict_sign L (fderiv ℝ θ z) u v (chartB_symm H.g H.lorentz p z) uData.2.2.2.1 vData.2.2.2.1 cross one positive
  have central:θ z=0:=by change c⁻¹*ρ z=0;rw [rz,mul_zero]
  have smooth:ContDiffAt ℝ ∞ θ z:=by
    change ContDiffAt ℝ ∞ (fun y=>c⁻¹ • ρ y) z
    exact sm.const_smul c⁻¹
  refine ⟨θ,central,smooth,one,signs.2,positive,?_⟩
  filter_upwards [real] with w value
  refine Iff.trans ?_ value
  change c⁻¹*ρ w=0 ↔ ρ w=0
  exact ⟨fun hit=>(mul_eq_zero.mp hit).resolve_left (inv_ne_zero nz),fun h=>by rw [h,mul_zero]⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.any_actual_side_specific_cut_with_a_spacelike_physical_defining_kernel_has_its_own_normalized_defining_function_reading_one_on_the_upper_null_and_strictly_negative_on_the_lower_outgoing_null_without_an_orientation_input
