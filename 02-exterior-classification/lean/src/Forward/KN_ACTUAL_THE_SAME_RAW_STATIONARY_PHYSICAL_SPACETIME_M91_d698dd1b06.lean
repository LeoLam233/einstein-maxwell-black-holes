import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_COMPLEX_KILLING_FIELD_IN_EVERY_HODGE_POSITIVE_SOURCE_BOX_IS_THE_PULLBACK_OF_ONE_PAIR_OF_GENUINE_ORIGINAL_SPACETIME_TENSORS_INCLUDING_THEIR_TWIST_M91
import TOD2_FORWARD_KN_ACTUAL_THE_SECOND_TRANSFORMED_COMPLEX_FIELD_IS_A_SINGLE_UNSCALED_RANK_PULL_OF_THE_ORIGINAL_CORRECTED_KILLING_FORM_WITH_PHASE_MINUS_CONJUGATE_U_OVER_TWO_U_AT_ZERO_COSINE_M91
import TOD2_FORWARD_KN_ACTUAL_THE_INTRINSIC_STATIONARY_RANK_PULL_ACTS_ON_AN_ARBITRARY_PAIR_OF_GENUINE_TWO_FORMS_AS_THE_FULL_NATIVE_COMPLEX_FOUR_BY_FOUR_TRANSFER_FOR_THE_SAME_CLOCK_AND_METRIC_M91
import TOD2_FORWARD_KN_ACTUAL_EVERY_ORBIT_CHART_REGISTERS_ALL_TEN_ENTRIES_OF_THE_SAME_GLOBAL_TRANSFORMED_METRIC_AND_ITS_SAME_PHYSICAL_SECTION_AND_KILLING_COVECTOR_ON_THE_WHOLE_OPEN_ROOM_M85
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open KNConverse

def knActualGlobalOriginalHorizontalSecondFieldAt
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (x:M):ChartBilinear×ChartBilinear:=
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let R:=knActualPhysicalCorrectedRealTwo H' o (fun p=>α*D.electric p) (fun p=>α*D.magnetic p) x
  let I:=actualCorrectedTwistTwo H' o (fun p=>α*D.electric p) (fun p=>α*D.magnetic p) x
  let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
  let d:=Complex.normSq (chiAngle U (Real.pi/2))
  let c:= -(star U/(2*U))
  let T:=α • H.T x
  let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let A:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g x) T dt d) d
  (knActualBilinearComplexRankReal R I A c,knActualBilinearComplexRankImag R I A c)

theorem kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun x=>α*D.electric x
    let b:=fun x=>α*D.magnetic x
    let HR:=knActualPhysicalCorrectedRealTwo H' o a b
    let HI:=actualCorrectedTwistTwo H' o a b
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let δ:=registeredAngleD U (Real.pi/2)
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g δ
    let Z:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target → 1+g y 0 0≠0 → U y≠0 →
    actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) y=
      registeredAngleSecond U (actualRecoveryNativeOriginalComplexTensor s HR HI) w (Real.pi/2) y:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg o a b HR HI W s g U δ w Z ss ei target safe un
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let T:E:=α • H.T (s y)
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)
  obtain ⟨sc,_,dd⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei target
  have time:L (eAxis 0)=T:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sc.mdifferentiableAt (by simp))
  have clock(i:Ix4):dt (L (eAxis i))=stationTime i:=by
    change (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i))=_
    rw [dd];fin_cases i <;> rfl
  have dn:δ y≠0:=by
    change Complex.normSq (chiAngle (U y) (Real.pi/2))≠0
    rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr un).ne'
  let c:= -(star (U y)/(2*U y))
  let K:=actualRecoveryNativeOriginalComplexTensor s HR HI
  have value:=kn_actual_same_rank_and_complex_weight_on_two_actual_physical_fields_are_their_true_complex_matrix_pull_on_every_one_of_the_four_real_native_tangent_columns (H.g (s y)) (HR (s y)) (HI (s y)) L T dt (δ y) dn time clock c
  rw [kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient U K w y un]
  change actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) y=scaleForm c (realFrameComplexPull (actualRankA stationTime (actualRecoveryNativeGaugeFromOldMetric g δ y) (δ y)) (K y))
  rw [kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock g δ y safe]
  exact value
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section
