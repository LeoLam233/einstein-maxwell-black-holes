import TOD2_FORWARD_KN_ACTUAL_THE_SIGNED_PROJECTIVE_TRANSFORMATION_IS_EXACTLY_INVERTIBLE_ON_EVERY_ORIGINAL_PHYSICAL_TANGENT_SPACE_AND_PRESERVES_THE_COMPLETE_LORENTZ_SIGNATURE_ACROSS_ERGOREGIONS_M86
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_ERNST_AND_THE_ORIGINAL_KILLING_SECTION_DEFINE_ONE_GLOBAL_TRANSFORMED_METRIC_WHOSE_NATIVE_TENSOR_PULL_IS_THE_CERTIFIED_FORWARD_TRANSFORM_M83
import TOD2_FORWARD_KN_ACTUAL_EVERY_NATIVE_SECTION_CHART_OF_THE_ORIGINAL_SMOOTH_GRAPH_HAS_A_REAL_SMOOTH_CLOCK_AND_ITS_TRUE_FOUR_DIFFERENTIALS_AT_EVERY_POINT_NOT_ONLY_THE_CHART_CENTER_M81
import integration_tod3.RestActualPhysicalGraphNativeMetricAtlas
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4350000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (z:H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
    (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) z.val) (D.a⁻¹ • H.T z.val)=(1:ℝ):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro ss
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let q:=(W.symm z).2
  let e:=restMassActualNativeIntrinsicOpenChart q
  have qe:q∈e.source:=mem_extChartAt_source q
  have ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target:=contMDiffOn_extChartAt_symm q
  let y:=restMassActualProductChartWrite W e D.a⁻¹ z
  let s:=fun w:E=>(restMassActualProductChartRead W e D.a⁻¹ w).val
  have ty:restActualGraphProjection y∈e.target:=by
    change restActualGraphProjection (restTimeWrittenSlice _ (e q))∈e.target
    rw [rest_actual_graph_projection_slice];exact e.map_source qe
  have sy:s y=z.val:=congrArg (fun p:H.actualOutsideOpen=>p.val)
    (rest_mass_actual_product_chart_write_read_exact W e D.a⁻¹ (inv_ne_zero D.a0.ne') z qe)
  obtain ⟨sm,_,axis⟩:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss ei ty
  have t:(mfderiv NativeSpaceTimeModel STModel s y) (eAxis 0)=D.a⁻¹ • H.T (s y):=
    kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e y (sm.mdifferentiableAt (by simp))
  have c:(mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) (s y)) ((mfderiv NativeSpaceTimeModel STModel s y) (eAxis 0))=(1:ℝ):=axis (eAxis 0)
  rw [t,sy] at c;exact c

theorem kn_actual_the_whole_transformed_physical_metric_on_the_original_DOC_has_its_genuine_Lorentz_signature_from_the_first_maximal_lapse_and_true_second_graph_clock_even_in_ergoregions
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ → ∀x∈H.outside,∃Λ:TVec x≃L[ℝ]E,∀u v,
      knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ x u v= -(Λ u 0*Λ v 0)+∑i:Fin 3,Λ u i.succ*Λ v i.succ:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ss x hx
  let z:H.actualOutsideOpen:=⟨x,hx⟩
  let v:TVec x:=D.a⁻¹ • H.T x
  let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
  let δ:=Complex.normSq (chiAngle U (Real.pi/2))
  have g:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un lapse x hx
  have norm:H.g x v v=D.a⁻¹^2*H.g x (H.T x) (H.T x):=by
    change H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)=_
    rw [(H.g x (D.a⁻¹ • H.T x)).map_smul,(H.g x).map_smul]
    change D.a⁻¹*(D.a⁻¹*H.g x (H.T x) (H.T x))=_
    ring
  have good:1+H.g x v v≠0:=by rw [norm];simpa only [sub_neg_eq_add] using g.1.ne'
  have dp:0<δ:=by
    change 0<Complex.normSq (chiAngle U (Real.pi/2))
    rw [KNConverse.kn_sZero_actual_angle_uses_U]
    exact Complex.normSq_pos.mpr (fun h=>by have a:=g.2.1;change 0<U.re at a;rw [h] at a;exact (lt_irrefl _ a))
  have clk:dt v=(1:ℝ):=kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas H D σ z ss
  obtain ⟨L,hL⟩:=H.lorentz x
  obtain ⟨_,_,_,Λ,_,real⟩:=kn_actual_the_projective_rank_pull_has_an_explicit_sherman_morrison_inverse_on_the_genuine_physical_tangent_and_preserves_the_original_Lorentz_signature_without_a_timelike_Killing_assumption (H.g x) v dt δ dp good clk L hL
  exact ⟨Λ,real⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_whole_transformed_physical_metric_on_the_original_DOC_has_its_genuine_Lorentz_signature_from_the_first_maximal_lapse_and_true_second_graph_clock_even_in_ergoregions
