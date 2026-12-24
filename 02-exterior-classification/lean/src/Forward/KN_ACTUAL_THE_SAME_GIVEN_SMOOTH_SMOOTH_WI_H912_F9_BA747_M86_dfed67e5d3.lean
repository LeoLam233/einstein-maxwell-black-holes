import TOD2_FORWARD_KN_ACTUAL_THE_SPATIAL_GRAM_OF_THE_GLOBAL_TRANSFORMED_METRIC_IS_A_SMOOTH_EXPLICIT_RATIONAL_EXPRESSION_IN_THE_SAME_OLD_FOUR_METRIC_AND_MARKED_ERNST_ON_THE_GIVEN_SECTION_M86
import TOD2_FORWARD_KN_ACTUAL_EVERY_ORBIT_CHART_REGISTERS_ALL_TEN_ENTRIES_OF_THE_SAME_GLOBAL_TRANSFORMED_METRIC_AND_ITS_SAME_PHYSICAL_SECTION_AND_KILLING_COVECTOR_ON_THE_WHOLE_OPEN_ROOM_M85
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_INPUT_MAKES_ITS_OWN_ADM_ERNST_SMOOTH_EVERYWHERE_AND_ITS_TRUE_RADIAL_POTENTIAL_SMOOTH_WHEREVER_THE_ACTUAL_PHYSICAL_RADIAL_VALUE_IS_POSITIVE_M79
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_entire_spatial_Gram_of_the_genuine_horizontal_section_is_smooth_in_its_native_original_atlas_from_the_raw_metric_Ernst_and_original_projective_gap
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside)
    (gap:∀x∈H.outside,0<1+H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)) (i j:Ix3):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=A.chart q
    let B:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let κ:=fun b=>(σ b).val
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContDiffOn ℝ ∞ (fun x=>knActualOriginalSectionIntrinsicMetric A κ B q x i j) e.target:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro e B κ ss ei
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let t:=fun b=>(D.product.symm (σ b)).1
  let s₀:=restMassActualProductChartRead W e D.a⁻¹
  let s:=fun z:E=>(s₀ z).val
  let O:=restActualGraphProjection ⁻¹' e.target
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
  let U:=originalU Er
  let δ:=registeredAngleD U (Real.pi/2)
  let w:=actualRecoveryNativeGaugeFromOldMetric g δ
  let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
  have op:IsOpen O:=e.open_target.preimage restActualGraphProjection.continuous
  have ts:ContMDiff CutModel RModel ∞ t:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  obtain ⟨ws,_⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product t ts D.productSmooth D.productInverseSmooth
  have sr:ContMDiffOn NativeSpaceTimeModel STModel ∞ s O:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn (rest_mass_actual_product_chart_read_smooth W e D.a⁻¹ ws ei)
  have gs:=rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor s H.g H.g_smooth O op sr
  have er:ContDiffOn ℝ ∞ Er O:=contMDiffOn_iff_contDiffOn.mp ((kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input H D).comp sr (fun z _=>(s₀ z).property))
  have us:ContDiffOn ℝ ∞ U O:=(contDiffOn_const.sub er).div_const 2
  have ds:ContDiffOn ℝ ∞ δ O:=by
    have re:=Complex.reCLM.contDiff.comp_contDiffOn us
    have im:=Complex.imCLM.contDiff.comp_contDiffOn us
    have same:δ=(fun y=>(U y).re*(U y).re+(U y).im*(U y).im):=by
      funext z
      simp [δ,registeredAngleD,chiAngle,cosAngle,denominator,Complex.normSq_apply]
    rw [same];exact (re.mul re).add (im.mul im)
  have pos(z:E) (hz:z∈O):1+g z 0 0≠0:=by
    have T:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e z ((sr.contMDiffAt (op.mem_nhds hz)).mdifferentiableAt (by simp))
    change 1+H.g (s z) (mfderiv NativeSpaceTimeModel STModel s z (eAxis 0)) (mfderiv NativeSpaceTimeModel STModel s z (eAxis 0))≠0
    rw [T];exact (gap (s z) (s₀ z).property).ne'
  have sy(z:E) (_hz:z∈O) (k:Ix3):g z k.succ 0=g z 0 k.succ:=by
    let u:=mfderiv NativeSpaceTimeModel STModel s z (eAxis k.succ)
    let v:=mfderiv NativeSpaceTimeModel STModel s z (eAxis 0)
    change H.g (s z) u v=H.g (s z) v u
    obtain ⟨L,hL⟩:=H.lorentz (s z)
    rw [hL,hL,mul_comm (L u 0)]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  have met:ContDiffOn ℝ ∞ (fun z=>G z i.succ j.succ) O:=kn_actual_all_six_spatial_slots_of_one_canonical_native_rank_metric_are_smooth_on_every_original_regular_room_without_any_Einstein_or_primitive_equation g δ O gs ds pos sy i j
  let S₀:=restTimeWrittenSlice 0
  have sz:MapsTo S₀ e.target O:=fun z hz=>by change restActualGraphProjection (restTimeWrittenSlice 0 z)∈e.target;rwa [rest_actual_graph_projection_slice]
  have Ssmooth:ContDiff ℝ ∞ S₀:=by
    change ContDiff ℝ ∞ (fun z=>(0:ℝ) • eAxis 0+restSpatialToSpaceTime z)
    exact contDiff_const.add restSpatialToSpaceTime.contDiff
  apply (met.comp Ssmooth.contDiffOn sz).congr
  intro x hx
  have w:=kn_actual_the_original_section_itself_measures_the_true_transformed_four_metric_spatial_restriction_and_covariant_shift_on_whole_registered_open_charts H D σ sect A q x ss ei hx (pos _ (sz hx))
  exact congrArg (fun m:SpinRealMatrix=>m i j) w.1

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_entire_spatial_Gram_of_the_genuine_horizontal_section_is_smooth_in_its_native_original_atlas_from_the_raw_metric_Ernst_and_original_projective_gap
