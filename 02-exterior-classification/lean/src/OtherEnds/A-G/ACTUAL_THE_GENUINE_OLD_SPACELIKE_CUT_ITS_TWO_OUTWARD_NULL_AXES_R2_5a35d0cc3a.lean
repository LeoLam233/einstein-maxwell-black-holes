import TOD6_OTHER_END_ACTUAL_EACH_ORIGINAL_SPACELIKE_CUT_POINT_IN_THE_ACTUAL_SPACETIME_HAS_A_FULL_SMOOTH_DEFINING_COVECTOR_WITH_SPACELIKE_KERNEL_AND_TRUE_UNIT_READING_ON_EVERY_CHOSEN_NONZERO_NULL_COLUMN
import TOD6_OTHER_END_ACTUAL_A_REAL_CUT_NORMAL_WITH_SPACELIKE_KERNEL_NORMALIZED_ON_ONE_FUTURE_NULL_AXIS_IS_STRICTLY_POSITIVE_ON_THE_OTHER_AND_NEGATIVE_ON_THE_OUTGOING_PAST_AXIS_R2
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

theorem ClassificationInput.the_original_spacelike_cut_at_an_actual_selected_corner_owns_one_true_physical_defining_height_whose_two_original_outward_null_time_derivatives_have_opposite_strict_signs
    [MeasurableSpace M] [BorelSpace M] (H:ClassificationInput (M:=M) (S:=S)) (x:S) (D:H.OriginalOneSideCornerJetBox (H.cut.inclusion x))
    (future:FutureTimelike H.g H.timeDirection (H.cut.inclusion x) (chartBackward (H.cut.inclusion x) (H.cut.inclusion x) (D.frame (1,0)))):
    let p:=H.cut.inclusion x
    let e:=extChartAt STModel p
    let z:=e p
    let G:=coordTensor H.g p
    let u:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z
    let v:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z
    ∃ρ:SpaceTimeModel→ℝ,ρ z=0 ∧ ContDiffAt ℝ ∞ ρ z ∧ fderiv ℝ ρ z u=1 ∧ fderiv ℝ ρ z (-v)<0 ∧
      (∀w:SpaceTimeModel,w≠0→fderiv ℝ ρ z w=0→0<chartB G z w w) ∧
      ∀ᶠ y in 𝓝 z,ρ y=0 ↔ e.symm y∈range H.cut.inclusion:=by
  intro p e z G u v
  let B:=chartB G z
  have mix:B v u<0:=(D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection future).1
  have un:u≠0:=by intro h;rw [h,map_zero] at mix;exact (lt_irrefl 0) mix
  obtain ⟨_,_,vv,uu,_,_,_,_⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  obtain ⟨ρ,r0,sc,one,sp,exactCut⟩:=H.the_actual_original_spacelike_cut_owns_a_smooth_exact_defining_function_with_spacelike_kernel_and_unit_reading_on_any_given_original_nonzero_null_column x u un uu
  have toward:=a_covector_positive_on_one_actual_future_null_axis_and_with_spacelike_kernel_reads_both_distinct_future_axes_with_the_same_strict_sign B (fderiv ℝ ρ z) u v (chartB_symm H.g H.lorentz p z) uu vv mix one sp
  exact ⟨ρ,r0,sc,one,toward.2,sp,exactCut⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_spacelike_cut_at_an_actual_selected_corner_owns_one_true_physical_defining_height_whose_two_original_outward_null_time_derivatives_have_opposite_strict_signs
