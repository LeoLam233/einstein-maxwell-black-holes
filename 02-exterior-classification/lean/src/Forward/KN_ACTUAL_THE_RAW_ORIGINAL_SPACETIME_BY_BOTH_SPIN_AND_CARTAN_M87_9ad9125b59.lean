import TOD2_FORWARD_KN_ACTUAL_THE_SAME_GIVEN_SMOOTH_PHYSICAL_SECTION_AND_RAW_MARKED_FIELDS_MAKE_ALL_SIX_NATIVE_HORIZONTAL_METRIC_COMPONENTS_SMOOTH_WI_H912F9BA747_M86
import integration_tod3.RestActualPhysicalGraphNativeMetricAtlas
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_bare_formulas_for_the_original_section_and_one_genuine_horizontal_spacelike_condition_produce_the_same_entire_spatial_atlas_for_the_spin_and_recovery_arguments_with_no_separately_registered_metric
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (gap:∀x∈H.outside,0<1+H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let G:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart q) (A.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q).target) →
    (∀q,∀u:TangentSpace CutModel q,u≠0→0<G (κ q) (mfderiv CutModel STModel κ q u) (mfderiv CutModel STModel κ q u)) →
    ∃C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside),C.chart=A.chart ∧
      (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ G q z) ∧
      ∀q z,z∈(C.chart q).target→∀i j,
        C.metric q z i j=G (κ ((C.chart q).symm z))
          (mfderiv NativeSpaceModel STModel (κ∘(C.chart q).symm) z (endUnitAxis i))
          (mfderiv NativeSpaceModel STModel (κ∘(C.chart q).symm) z (endUnitAxis j)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ G ss ec ei sp
  have ks:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have sym(p:M) (u v:TVec p):G p u v=G p v u:=by
    let d:=Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D p)/2) (Real.pi/2))
    let T:=D.a⁻¹ • H.T p
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p
    let j:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g p) T dt d) d
    have sy (a b:TVec p):H.g p a b=H.g p b a:=by
      obtain ⟨K,hK⟩:=H.lorentz p
      calc
        _ = -(K a 0*K b 0)+∑i:Fin 3,K a i.succ*K b i.succ := hK a b
        _ = -(K b 0*K a 0)+∑i:Fin 3,K b i.succ*K a i.succ := by
          rw [mul_comm (K a 0)]
          congr 1
          exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
        _ = _ := (hK b a).symm
    exact congrArg (fun b:ℝ=>d*b) (sy (j u) (j v))
  have reg(q:OrbitSpace H.flow H.outside):ContMDiffOn NativeSpaceModel STModel ∞ (κ ∘ (A.chart q).symm) (A.chart q).target:=ks.comp_contMDiffOn (ei q)
  let C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside):={
    chart:=A.chart
    memSource:=A.memSource
    metric:=fun q=>knActualOriginalSectionIntrinsicMetric A κ G q
    metricPositive:=fun q z hz=>rest_mass_actual_native_chart_det_positive_of_same_spacelike_graph κ G (A.chart q) z hz ks (ec q) (ei q) sym sp
    metricSmooth:=fun q i j=>kn_actual_the_entire_spatial_Gram_of_the_genuine_horizontal_section_is_smooth_in_its_native_original_atlas_from_the_raw_metric_Ernst_and_original_projective_gap H D σ sec A q gap i j ss (ei q)
    transitionDiff:=A.transitionDiff
    metricTransition:=by
      intro p q x hx
      have ps:= (A.chart p).map_source hx.1
      have qs:= (A.chart q).map_source hx.2
      exact rest_mass_actual_native_section_metric_overlap_from_actual_maps κ G (A.chart p) (A.chart q) x hx
        ((reg p).contMDiffAt ((A.chart p).open_target.mem_nhds ps))
        ((reg q).contMDiffAt ((A.chart q).open_target.mem_nhds qs))
        (A.transitionDiff p q x hx)}
  exact ⟨C,rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_bare_formulas_for_the_original_section_and_one_genuine_horizontal_spacelike_condition_produce_the_same_entire_spatial_atlas_for_the_spin_and_recovery_arguments_with_no_separately_registered_metric
