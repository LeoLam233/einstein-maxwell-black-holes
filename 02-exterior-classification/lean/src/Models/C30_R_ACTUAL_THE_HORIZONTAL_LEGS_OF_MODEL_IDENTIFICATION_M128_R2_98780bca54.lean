import TOD2_C30R_ACTUAL_THE_ENTIRE_HORIZONTAL_METRIC_AND_EVERY_NATIVE_SPATIAL_PAIRING_OF_THE_GENUINE_SECTION_PERSIST_AT_ALL_ORIGINAL_STATIONARY_TIMES_IN_ITS_OWN_MARKED_ORBIT_CHARTS_M127_R2
import integration_tod3.RecoveryActualAllFourOriginalSectionJetsAreReadOnTheSameSmoothNativeTangentChart
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import integration_tod3.RestActualParallelGraphSpatialSpeed

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/- The spatial Gram needed by the developed MP/round reconstruction is
obtained from the *actual derivative of the orbit map*.  It is not a new
spatial projection on four-tangents. The statement even holds before
zero costs or a zero shift have been imposed. -/
set_option maxHeartbeats 4200000 in
theorem kn_actual_the_spacetime_metric_of_the_clock_horizontal_projection_of_two_arbitrary_DOC_tangents_is_already_the_physical_orbit_chart_Gram_on_its_own_original_projection_derivative
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T:=fun x:M=>D.a⁻¹ • H.T x
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ g₀ q y) →
      ∀z:H.actualOutsideOpen,let x:=z.val
        let q:=H.actualOrbitProjection z
        let e:=C.chart q
        let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel cl x
        let Y:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H C q) x
        ∀u v:TVec x,g₀ x (u-dt u • T x) (v-dt v • T x)=endMatrixPair (C.metric q (e q)) (Y u) (Y v):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ cl g₀ T ss ce ci native z x q e dt Y
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let s:=fun k:E=>(restMassActualProductChartRead W e D.a⁻¹ k).val
  let f:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W e D.a⁻¹)
  let y:=f x
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let g:=restMassActualNativeSpacetimeTensorPull s g₀
  obtain ⟨coord,word,_,_,_,_,_,_⟩:=actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ C z ss (ce q) (ci q)
  change s y=x at coord
  change y=restTimeWrittenSlice (cl x) (e q) at word
  have h0:ContDiffOn ℝ ∞ ((fun _:OrbitSpace H.flow H.outside=>(0:ℝ)) ∘ e.symm) e.target:=contDiffOn_const
  obtain ⟨onto,read⟩:=actual_recovery_original_clock_all_spaces_and_lapse_derivatives_on_the_same_native_static_section H D σ C (fun _=>0) z ss (ce q) (ci q) h0
  change Surjective L at onto
  have time(a:E):dt (L a)=a 0:=(read a).1
  have space(a:E):Y (L a)=restActualGraphProjection a:=(read a).2.1
  have hq:q∈e.source:=C.memSource q
  have block:restMassPhysicalSpatialBlock g y=C.metric q (e q):=by
    rw [word]
    exact kn_actual_the_native_spatial_block_of_the_transformed_metric_at_every_original_stationary_clock_is_exactly_the_same_marked_section_Gram_in_every_true_orbit_chart H D σ sec C ss ce ci native q (e q) (e.map_source hq) (cl x)
  have horizontal(a b:TVec x)(ha:dt a=0)(hb:dt b=0):g₀ x a b=endMatrixPair (C.metric q (e q)) (Y a) (Y b):=by
    obtain ⟨w,hw⟩:=onto a
    obtain ⟨k,hk⟩:=onto b
    have w0:w 0=0:=(time w).symm.trans ((congrArg dt hw).trans ha)
    have k0:k 0=0:=(time k).symm.trans ((congrArg dt hk).trans hb)
    have ww:restSpatialToSpaceTime (restActualGraphProjection w)=w:=rest_mass_actual_written_spatial_lift_right_on_time_zero w w0
    have kk:restSpatialToSpaceTime (restActualGraphProjection k)=k:=rest_mass_actual_written_spatial_lift_right_on_time_zero k k0
    have pair:chartB g y w k=g₀ x a b:=by
      change chartB (restMassActualNativeSpacetimeTensorPull s g₀) y w k=_
      rw [actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings]
      change g₀ (s y) (L w) (L k)=g₀ x a b
      rw [hw,hk,coord]
    have pure:=rest_mass_actual_spatial_lift_pair_only_true_spatial_block g y (restActualGraphProjection w) (restActualGraphProjection k)
    rw [ww,kk,block] at pure
    exact pair.symm.trans (pure.trans (by rw [←space w,←space k,hw,hk]))
  have norm:dt (T x)=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss z
  have yo:Y (T x)=0:=(actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T H D σ C (fun _=>0) z q D.a⁻¹).2
  let hor:=fun a:TVec x=>a-dt a • T x
  have vanish(a:TVec x):dt (hor a)=0:=by change dt (a-dt a • T x)=0;rw [map_sub,map_smul,smul_eq_mul,norm,mul_one,sub_self]
  have same(a:TVec x):Y (hor a)=Y a:=by change Y (a-dt a • T x)=_;rw [map_sub,map_smul,yo,smul_zero,sub_zero]
  intro u v
  have s₀:=horizontal (hor u) (hor v) (vanish u) (vanish v)
  rw [same,same] at s₀
  exact s₀
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_spacetime_metric_of_the_clock_horizontal_projection_of_two_arbitrary_DOC_tangents_is_already_the_physical_orbit_chart_Gram_on_its_own_original_projection_derivative
