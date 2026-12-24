import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ORIGINAL_SPACETIME_AND_ONE_HORIZONTALLY_SPACELIKE_SECTION_BUILD_ONE_WHOLE_SPATIAL_METRIC_ATLAS_WITH_TRUE_OVERLAP_LAWS_USED_UNCHANGED_BY_BOTH_SPIN_AND_CARTAN_M87
import TOD2_FORWARD_KN_ACTUAL_EVERY_POINT_OF_THE_GENUINE_HORIZONTAL_SECTION_ADMITS_A_REAL_SMOOTH_POSITIVE_ORBIT_CHART_OBTAINED_FROM_ANY_PRESCRIBED_CHART_BY_AT_MOST_ONE_SPATIAL_REFLECTION_M89
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_physical_stationary_source_and_its_two_genuine_sections_construct_one_spatial_atlas_with_every_chart_positive_for_the_same_spacetime_Hodge_and_every_metric_slot_intrinsic
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let κ:=fun q=>(σ q).val
    let κo:=fun q=>(σo q).val
    let B:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    ContMDiff CutModel STModel ∞ σo → ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (charts q) (charts q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (charts q).symm (charts q).target) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<H.g (κo q) (mfderiv CutModel STModel κo q v) (mfderiv CutModel STModel κo q v)) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<B (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    ∃A C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside),C.chart=A.chart ∧
      (∀q,A.metric q=restMassActualNativeSpatialSectionPull (κo∘(A.chart q).symm) H.g) ∧
      (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ B q z) ∧
      (∀x∈H.outside,0<1+H.g x (α • H.T x) (α • H.T x)) ∧
      ∀q,let e:=C.chart q
        let y:=actualAxisRepack.symm (0,e q)
        let f:=fun z:E=>extChartAt STModel (κ q) (restMassActualProductChartRead W e α z).val
        (e=charts q ∨ e=knActualReflectedPhysicalOrbitChart (charts q)) ∧
        ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target ∧
        0<o.sign (κ q) (f y)*(actualChartJacobian f y).det:=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro α H' reg o κ κo B W soc sc cf ci oldpos newpos
  have orient(q:OrbitSpace H.flow H.outside):=kn_actual_a_positive_spatial_orbit_marking_for_the_physical_spacetime_Hodge_exists_at_every_genuine_original_section_point_and_can_be_obtained_from_any_given_label_without_a_new_gauge H D σ hs q (charts q) (mem q) sc (cf q) (ci q)
  choose c mark cm cc cinv cpos using orient
  have sym(x:M) (u v:TVec x):H.g x u v=H.g x v u:=by
    obtain ⟨K,hK⟩:=H.lorentz x
    rw [hK,hK,mul_comm (K u 0)]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  have oc:ContMDiff CutModel STModel ∞ κo:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp soc
  let A:=restMassActualNativeMetricAtlasOfSpacelikeGraph κo oc H.g H.g_smooth sym oldpos c cm cc cinv
  have gap(x:M) (hx:x∈H.outside):0<1+H.g x (α • H.T x) (α • H.T x):=by
    have g:=(kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x hx).1
    change 0<1- -(α^2*H.g x (H.T x) (H.T x)) at g
    rw [(H.g x (α • H.T x)).map_smul,(H.g x).map_smul]
    change 0<1+α*(α*H.g x (H.T x) (H.T x));nlinarith only [g]
  obtain ⟨C,ac,read,_⟩:=kn_actual_the_bare_formulas_for_the_original_section_and_one_genuine_horizontal_spacelike_condition_produce_the_same_entire_spatial_atlas_for_the_spin_and_recovery_arguments_with_no_separately_registered_metric H D σ hs A gap sc cc cinv newpos
  refine ⟨A,C,ac,fun _=>rfl,read,gap,?_⟩
  intro q
  rw [ac]
  exact ⟨mark q,cc q,cinv q,cpos q⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_physical_stationary_source_and_its_two_genuine_sections_construct_one_spatial_atlas_with_every_chart_positive_for_the_same_spacetime_Hodge_and_every_metric_slot_intrinsic
