import integration_tod3.RecoveryActualNativeSectionContractionsTransportBothPhysicalRankOneFieldsOnAllOriginalTangents

/-! The physical forward equations need only be established once in
the same section-adapted chart of the original DOC. Its actual
normalized time direction, three spatial and lapse differential
rows, and surjectivity on physical tangents have already been
proved from H. The only old fields appearing here are the native
read of H.g and the true duality-unrotation of H.F. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_the_same_adapted_local_positive_static_rank_equations_imply_the_entire_original_forward_slice
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let x:=z.val
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun v:SpaceTimeModel=>(restMassActualProductChartRead W e D.a⁻¹ v).val
    let f:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W e D.a⁻¹)
    let y:=f x
    let N:=actualRecoveryOriginalOrbitLapse H u
    let n:=fun v:SpaceTimeModel=>Real.exp (u (e.symm (restActualGraphProjection v)))
    let E:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let K:=mpScale (N x)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → ContDiffOn ℝ ∞ (u ∘ e.symm) e.target →
    ∀(G B:Cov2) (w:Ix4→ℝ),w 0=1-K → (∀i:Ix3,w i.succ=0) →
      G y=K • ((actualRankA stationTime w K).transpose*restMassActualNativeSpacetimeTensorPull s H.g y*actualRankA stationTime w K) →
      B y=(actualRankA stationTime w K).transpose*restMassActualNativeSpacetimeTensorPull s E y*actualRankA stationTime w K →
      actualRecoveryForwardStaticSlots (N x) (A.metric q (e q)) (eAxis 0) (axisRead 0).toLinearMap (fderiv ℝ n y).toLinearMap
        restActualGraphProjection.toLinearMap (actualRecoveryRealTwoLegs (chartB G y)) (actualRecoveryRealTwoLegs (chartB B y)) →
      actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro x q e W s f y N n E K σs ec ei us G B w w₀ wsp gread eread slots
  let L:SpaceTimeModel→L[ℝ]TVec x:=mfderiv NativeSpaceTimeModel STModel s y
  let T:=D.a⁻¹ • H.T x
  let t:TVec x→ₗ[ℝ]ℝ:=(mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x).toLinearMap
  let dn:TVec x→ₗ[ℝ]ℝ:=(mfderiv STModel RModel N x).toLinearMap
  let a:TVec x→ₗ[ℝ]SpaceModel:=(mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) x).toLinearMap
  let P:=actualRecoveryStaticForwardMap T ((1-K) • t) K
  let Pg:=K • actualRecoveryTrueBilinearPull (actualRecoveryRealTwoLegs (H.g x)) P
  let Pe:=actualRecoveryTrueBilinearPull (actualRecoveryRealTwoLegs (E x)) P
  have point:s y=x:=(actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ A z σs ec ei).1
  obtain ⟨sur,rows⟩:=actual_recovery_original_clock_all_spaces_and_lapse_derivatives_on_the_same_native_static_section H D σ A u z σs ec ei us
  have tm (v:SpaceTimeModel):t (L v)=v 0 :=(rows v).1
  have dx (v:SpaceTimeModel):a (L v)=restActualGraphProjection v:=(rows v).2.1
  have nd (v:SpaceTimeModel):dn (L v)=fderiv ℝ n y v:=(rows v).2.2
  have ax:L (eAxis 0)=T:=by
    have onto:Surjective (L:SpaceTimeModel→TVec x):=sur
    obtain ⟨v,hv⟩:=onto T
    change L v=T at hv
    have et:t T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ σs z
    have ea:a T=0:=(actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T H D σ A u z q D.a⁻¹).2
    have vt:v 0=1:=(tm v).symm.trans ((congrArg t hv).trans et)
    have vp:restActualGraphProjection v=0:=(dx v).symm.trans ((congrArg a hv).trans ea)
    have vaxis:v=eAxis 0:=by
      have h:=rest_mass_actual_written_time_and_space_reconstitute_same_point v
      rw [←rest_mass_actual_harmonic_true_graph_projection_eq_spatial v,vp,vt] at h
      simpa [restTimeWrittenSlice] using h.symm
    rw [←vaxis,hv]
  let mv:=fun v:SpaceTimeModel=>v+((1-K)*v 0/K) • eAxis 0
  have move (v:SpaceTimeModel) : L (mv v)=P (L v):=by
    change L (v+((1-K)*v 0/K) • eAxis 0)=L v+(((1-K)*t (L v))/K) • T
    rw [L.map_add,L.map_smul,ax,tm]
  have real (R:MetricField M) (v l:SpaceTimeModel) : R (s y) (L (mv v)) (L (mv l))=R x (P (L v)) (P (L l)):=by rw [point,move,move]
  have met (v l:SpaceTimeModel) : Pg (L v) (L l)=chartB G y v l:=by
    have z₀:=actual_recovery_one_real_registered_native_rank_matrix_pulls_the_original_tensor_on_all_legs s H.g y G K K w w₀ wsp gread v l
    exact ((z₀.trans (congrArg (fun m:ℝ=>K*m) (real H.g v l)))).symm
  have em (v l:SpaceTimeModel) : Pe (L v) (L l)=chartB B y v l:=by
    have ed:B y=(1:ℝ) • ((actualRankA stationTime w K).transpose*restMassActualNativeSpacetimeTensorPull s E y*actualRankA stationTime w K):=by rwa [one_smul]
    have z₀:=actual_recovery_one_real_registered_native_rank_matrix_pulls_the_original_tensor_on_all_legs s E y B 1 K w w₀ wsp ed v l
    change chartB B y v l=1*E (s y) (L (mv v)) (L (mv l)) at z₀
    rw [one_mul] at z₀
    exact (z₀.trans (real E v l)).symm
  exact actual_recovery_static_horizontal_slots_transport_down_a_surjective_native_tangent_map L.toLinearMap sur (N x) (A.metric q (e q))
    (eAxis 0) T ax t dn a (axisRead 0).toLinearMap (fderiv ℝ n y).toLinearMap restActualGraphProjection.toLinearMap
    Pg Pe (actualRecoveryRealTwoLegs (chartB G y)) (actualRecoveryRealTwoLegs (chartB B y)) tm nd dx met em slots

#print axioms actual_recovery_the_same_adapted_local_positive_static_rank_equations_imply_the_entire_original_forward_slice
end
end EMClassification.Tod3.Recovery