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

def knActualComplexPhysicalHorizontalRankAt (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (R I:MetricField M) (c:M→ℂ) (x:M):ChartBilinear×ChartBilinear:=
  let α:=D.a⁻¹
  let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
  let d:=Complex.normSq (chiAngle U (Real.pi/2))
  let T:=α • H.T x
  let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let A:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g x) T dt d) d
  (knActualBilinearComplexRankReal (R x) (I x) A (c x),knActualBilinearComplexRankImag (R x) (I x) A (c x))

theorem kn_actual_every_original_complex_pair_has_one_intrinsic_complex_weighted_rank_pull_read_in_all_four_derivative_columns_of_each_marked_orbit_chart_with_no_extra_covariance
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (R I:MetricField M) (c:M→ℂ) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
    let d:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g d y
    let C:=knActualComplexPhysicalHorizontalRankAt H D σ R I c
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target → 1+g y 0 0≠0 → U y≠0 →
    actualRecoveryNativeOriginalComplexTensor s (fun x=>(C x).1) (fun x=>(C x).2) y=
      scaleForm (c (s y)) (realFrameComplexPull (actualRankA stationTime w (d y)) (actualRecoveryNativeOriginalComplexTensor s R I y)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro W s g U d w C ss ei target safe un
  let α:=D.a⁻¹
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let T:E:=α • H.T (s y)
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)
  obtain ⟨sc,_,axis⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei target
  have hT:L (eAxis 0)=T:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sc.mdifferentiableAt (by simp))
  have hdt(i:Ix4):dt (L (eAxis i))=stationTime i:=by
    change (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i))=_
    rw [axis];fin_cases i <;> rfl
  have pos:d y≠0:=by
    change Complex.normSq (chiAngle (U y) (Real.pi/2))≠0
    rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr un).ne'
  have ww:w=knActualPrimitiveOfSameSectionClock (g y) (d y) stationTime:=kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock g d y safe
  rw [ww]
  exact kn_actual_same_rank_and_complex_weight_on_two_actual_physical_fields_are_their_true_complex_matrix_pull_on_every_one_of_the_four_real_native_tangent_columns (H.g (s y)) (R (s y)) (I (s y)) L T dt (d y) pos hT hdt (c (s y))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_complex_pair_has_one_intrinsic_complex_weighted_rank_pull_read_in_all_four_derivative_columns_of_each_marked_orbit_chart_with_no_extra_covariance
