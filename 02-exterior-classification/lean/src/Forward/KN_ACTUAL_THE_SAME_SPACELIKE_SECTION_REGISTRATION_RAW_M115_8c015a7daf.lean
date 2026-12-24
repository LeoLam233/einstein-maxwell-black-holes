import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_PHYSICAL_HORIZONTAL_GRAM_OF_THE_GENUINE_SECTION_REMAINS_POSITIVE_IN_EVERY_NATIVE_ORBIT_CHART_FOR_EACH_NONZERO_SPATIAL_VECTOR_NOT_ONLY_ON_THE_DETERMINANT_M110
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ORIGINAL_SPACETIME_AND_ONE_HORIZONTALLY_SPACELIKE_SECTION_BUILD_ONE_WHOLE_SPATIAL_METRIC_ATLAS_WITH_TRUE_OVERLAP_LAWS_USED_UNCHANGED_BY_BOTH_SPIN_AND_CARTAN_M87
import integration_tod3.RestActualSpatialDivergencePairing
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryTransform
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let B:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,∀u:TangentSpace CutModel q,u≠0→0<B (κ q) (mfderiv CutModel STModel κ q u) (mfderiv CutModel STModel κ q u)) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ B q y) →
    (∀φ:OrbitSpace H.flow H.outside→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth C φ) ∧
    ∀q y,y∈(C.chart q).target→
      (∀i j,C.metric q y i j=C.metric q y j i) ∧
        ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q y) v:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ B ss ec ei sp cm
  have ks:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have sym(p:M) (u v:TVec p):B p u v=B p v u:=by
    let d:=Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D p)/2) (Real.pi/2))
    let T:=D.a⁻¹ • H.T p
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p
    let j:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g p) T dt d) d
    have sy (a b:TVec p):H.g p a b=H.g p b a:=by
      obtain ⟨K,hK⟩:=H.lorentz p
      calc
        _= -(K a 0*K b 0)+∑i:Fin 3,K a i.succ*K b i.succ:=hK a b
        _= -(K b 0*K a 0)+∑i:Fin 3,K b i.succ*K a i.succ:=by
          rw [mul_comm (K a 0)]
          congr 1
          exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
        _=_:=(hK b a).symm
    exact congrArg (fun b:ℝ=>d*b) (sy (j u) (j v))
  refine ⟨fun φ fs q=>contMDiffOn_iff_contDiffOn.mp (fs.comp_contMDiffOn (ei q)),?_⟩
  intro q y hy
  rw [cm q y]
  exact ⟨fun i j=>sym _ _ _,kn_actual_the_native_metric_of_the_actual_immersed_spacelike_section_is_positive_everywhere_in_each_of_its_real_orbit_charts_without_assuming_a_separate_coordinate_positivity κ B (C.chart q) y hy ks (ec q) (ei q) sp⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
