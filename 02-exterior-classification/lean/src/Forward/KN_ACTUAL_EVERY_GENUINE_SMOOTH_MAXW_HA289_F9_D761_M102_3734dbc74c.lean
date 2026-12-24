import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_SHIFT_COVECTOR_AND_SPATIAL_METRIC_ON_A_PHYSICAL_FINITE_FACE_HAVE_AN_EXACT_CLOCK_FREE_TWO_TANGENT_HF4EBA116D9_M100
import TOD2_FORWARD_KN_ACTUAL_ANY_PHYSICAL_COMPLEX_TWO_FORM_AND_ANY_ORIGINAL_SCALAR_WEIGHT_HAVE_ONE_GLOBAL_INTRINSIC_PROJECTIVE_PULL_IN_THE_NATIVE_FOUR_COLUMNS_OF_EACH_TRUE_HORIZONTAL_SECTION_CHART_M92
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_physical_normalized_ADM_section_has_the_true_clock_free_rank_on_all_spatial_tangents_reading_any_projective_complex_Maxwell_tensor_and_the_horizontally_transformed_metric_and_shift_in_the_same_collar
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (R I:MetricField M) (c:M→ℂ) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let x:=s y
    let G:=H.g x
    let T:=D.a⁻¹ • H.T x
    let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let d:=Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2))
    let L:SpaceModel→L[ℝ]E:=(mfderiv NativeSpaceTimeModel STModel s y).comp restSpatialToSpaceTime
    let S:=knActualPhysicalClockFreeHorizontalFaceRank G T
    let F:=knActualComplexPhysicalHorizontalRankAt H D σ R I c x
    let G':=knActualOriginalSectionTransformedMetricCLM G T dt d
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target → d≠0 → 1+G T T≠0 →
      F.1.bilinearComp L L=(knActualBilinearComplexRankReal (R x) (I x) S (c x)).bilinearComp L L ∧
      F.2.bilinearComp L L=(knActualBilinearComplexRankImag (R x) (I x) S (c x)).bilinearComp L L ∧
      G'.bilinearComp L L=d • (G.bilinearComp S S).bilinearComp L L ∧
      ∀v:SpaceModel,G' T (L v)=G T (L v)/(1+G T T):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro W s x G T dt d L S F G' ss ei target dz safe
  obtain ⟨sc,_,axis⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei target
  have hT:mfderiv NativeSpaceTimeModel STModel s y (eAxis 0)=T:=
    kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sc.mdifferentiableAt (by simp))
  have hc:dt T=(1:ℝ):=by
    rw [←hT]
    exact axis (eAxis 0)
  have zero(v:SpaceModel):dt (L v)=(0:ℝ):=by
    change dt (mfderiv NativeSpaceTimeModel STModel s y (restSpatialToSpaceTime v))=0
    exact axis (restSpatialToSpaceTime v)
  obtain ⟨_,fr,fi,met⟩:=kn_actual_both_real_and_imaginary_entries_of_a_projective_electrovac_two_form_restricted_to_the_genuine_section_have_a_clock_free_tensor_representative_in_both_columns_and_a_common_face_rank_with_the_metric G (R x) (I x) T dt d dz (c x) L zero
  refine ⟨fr,fi,met,?_⟩
  intro v
  have sy:G (L v) T=G T (L v):=actualMetric_symmetry H.g H.lorentz x (show TVec x from L v) (show TVec x from T)
  exact (kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock G T dt d dz safe hc (L v) (L v) (zero v) (zero v) sy).2.1
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_physical_normalized_ADM_section_has_the_true_clock_free_rank_on_all_spatial_tangents_reading_any_projective_complex_Maxwell_tensor_and_the_horizontally_transformed_metric_and_shift_in_the_same_collar
