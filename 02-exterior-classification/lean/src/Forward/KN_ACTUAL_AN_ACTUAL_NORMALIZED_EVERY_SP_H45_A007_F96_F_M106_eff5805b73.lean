import integration_tod3.RestActualNativeSectionRankFromOriginalProduct
import integration_tod3.RestActualNativeProductAdaptChain
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_SMOOTH_HORIZONTAL_SECTION_OF_THE_ORIGINAL_ADM_DATA_HAS_A_TRULY_CLOCK_FREE_PAIR_OF_SPATIAL_PROJECTIVE_MAXW_HA289F9D761_M102
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_on_every_actual_original_orbit_chart_the_normalized_clock_section_itself_pays_full_ambient_frame_rank_for_its_own_Komar_orientation_and_identifies_all_original_thin_tensor_slots_without_an_independent_rank_input
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀p,ContMDiffOn NativeSpaceModel STModel ∞ (fun y=>(σ ((C.chart p).symm y)).val) (C.chart p).target) ∧
    (∀p y,y∈(C.chart p).target→let s:=fun z=>(σ ((C.chart p).symm z)).val
      (restMassActualNativeSectionAmbientFrame H s (s y) y).det≠0) ∧
    ∀(p:OrbitSpace H.flow H.outside) (B:MetricField M),
      let s:=fun z:E=>(restMassActualProductChartRead W (C.chart p) D.a⁻¹ z).val
      let κ:=fun y=>(σ ((C.chart p).symm y)).val
      ∀y∈(C.chart p).target,restMassActualNativeSpatialSectionPull κ B y=
        restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s B) (restTimeWrittenSlice 0 y):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro W ss ec ei
  let h:=fun q:OrbitSpace H.flow H.outside=>(D.product.symm (σ q)).1
  have hc:ContMDiff CutModel RModel ∞ h:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  obtain ⟨ws,wi⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product h hc D.productSmooth D.productInverseSmooth
  have flow(t:ℝ) (q:OrbitSpace H.flow H.outside):(W (t,q)).val=H.flow.eval t (W (0,q)).val:=
    rest_mass_actual_graph_global_product_has_same_flow D.product h D.flow t q
  have point(q:OrbitSpace H.flow H.outside):D.product (h q,q)=σ q:=by
    have u:=D.orbit (D.product.symm (σ q)).1 (D.product.symm (σ q)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sec] at u
    have eq:(h q,q)=D.product.symm (σ q):=Prod.ext rfl u
    rw [eq,D.product.apply_symm_apply]
  have zero(q:OrbitSpace H.flow H.outside):W (0,q)=σ q:=by
    change D.product (0+h q,q)=σ q
    rw [zero_add,point]
  let P:RestActualNativeSection C H.outside:=restMassActualNativeSectionFromOriginalProduct W ws ei
  have ident:P.lift=(fun q=>(σ q).val):=by
    funext q
    change (W (0,q)).val=(σ q).val
    rw [zero q]
  constructor
  · intro p
    have z:=P.written p
    rw [ident] at z
    exact z
  constructor
  · intro p y hy
    have rr:=rest_mass_actual_native_section_rank_from_smooth_original_product (A:=C) W ws wi flow ec ei p y hy
    change (restMassActualNativeSectionAmbientFrame H (P.lift∘(C.chart p).symm) (P.lift ((C.chart p).symm y)) y).det≠0 at rr
    rw [ident] at rr
    exact rr
  · intro p B s κ y hy
    have id:s∘restTimeWrittenSlice 0=κ:=by
      funext v
      exact congrArg Subtype.val ((rest_mass_actual_graph_global_product_true_thin_section D.product h (C.chart p) D.a⁻¹ v).trans (point _))
    have target:restActualGraphProjection (restTimeWrittenSlice 0 y)∈(C.chart p).target:=by rwa [rest_actual_graph_projection_slice]
    have sc:=(kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ (C.chart p) (restTimeWrittenSlice 0 y) ss (ei p) target).1
    rw [←id]
    exact rest_mass_actual_thin_physical_section_is_same_full_spatial_block s B 0 y (sc.mdifferentiableAt (by simp))
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_every_actual_original_orbit_chart_the_normalized_clock_section_itself_pays_full_ambient_frame_rank_for_its_own_Komar_orientation_and_identifies_all_original_thin_tensor_slots_without_an_independent_rank_input
