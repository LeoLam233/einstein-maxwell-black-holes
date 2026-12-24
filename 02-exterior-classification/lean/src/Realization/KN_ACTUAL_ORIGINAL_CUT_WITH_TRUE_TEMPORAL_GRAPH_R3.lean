
import TOD2_REALIZATION_ACTUAL_ORIGINAL_CUT_FROM_NATIVE_TEMPORAL_GRAPH_R3
import TOD2_REALIZATION_KN_ACTUAL_INGOING_DOC_FROM_SAME_COFINAL_TUBE
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_SMOOTH_IMMERSED_CARTESIAN_GRAPH_R6
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_CLOCK_TEMPORAL_BOTH_CHARTS_R7
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9
import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4

/-! The one actual KN cut is the same connected, spacelike and
achronal graph in the full physical ambient manifold. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1890000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_cartesian_cut_source_is_connected (P:Parameters) :
    IsConnected (univ:Set (knActualShiftedCartesianOpen P)) := by
  let _ : ConnectedSpace (Ioi (outer P)):=isConnected_iff_connectedSpace.mp isConnected_Ioi
  let _ : ConnectedSpace KNUnitDirection:=kn_actual_native_unit_direction_is_connected
  let e:=knActualShiftedCartesianRadialSphereHomeomorph P
  have U : IsConnected (univ:Set (Ioi (outer P)×KNUnitDirection)):=
    connectedSpace_iff_univ.mp inferInstance
  simpa only [image_univ,e.surjective.range_eq] using U.image e e.continuous.continuousOn

theorem kn_actual_same_electrovac_admits_original_spacelike_native_cut
    (P:Parameters) (lo hi ρ τ:ℝ) (hl:lo<outer P) (hh:outer P<hi) (hρ:0<ρ) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let S:=knActualShiftedCartesianOpen P
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(_m:IsManifold STModel ∞ (Space e)) (g:MetricField (Space e)) (V:(x:Space e)→TVec x)
      (J:X→E≃L[ℝ]E),
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀x u v,g (exteriorIncl e x) (J x u) (J x v)=knActualNativeBLMetric P x u v)→
      (∀x u,FutureCausal g V (exteriorIncl e x) (J x u)↔
        FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) x u)→
      LorentzSignature g→
      (∀p q:(range (exteriorIncl e):Set (Space e)),CausalReach g V p.val q.val→
        CausalIn g V (range (exteriorIncl e)) p q)→
      ∃C:OriginalCut (S:=S) g V,
        C.inclusion=exteriorIncl e∘knActualOriginalCutGraph P ρ τ hρ ∧
        range C.inclusion=exteriorIncl e '' {y:X|knActualOriginalExteriorCutClock P ρ hρ y=τ}∧
        Disjoint (sliceEdge (range C.inclusion)) (range (exteriorIncl e)) := by
  intro X K e S
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  change ∀(_m:IsManifold STModel ∞ (Space e)) (g:MetricField (Space e)) (V:(x:Space e)→TVec x)
      (J:X→E≃L[ℝ]E),_
  intro m g V J DJ G O L Conf
  let _ : IsManifold STModel ∞ (Space e):=m
  let f:=exteriorIncl e
  let h:=original_exterior_openEmbedding e
  let w:=knActualOriginalExteriorCutClock P ρ hρ
  let j:=knActualOriginalCutGraph P ρ τ hρ
  have A (x:X) : installedOpenChart («E»:=E) f h x∈atlas E (Space e):=
    original_installed_open_chart_keeps_exact_linear_receiving_member knProductToPublishedModel f h x
      (Or.inl ⟨x,rfl⟩)
  have S₀ := kn_actual_native_cartesian_cut_source_is_connected P
  let _ : Nonempty X:=⟨j S₀.1.some⟩
  obtain ⟨Js,Ji⟩:=kn_actual_native_cut_same_cartesian_graph_has_smooth_tangent P ρ τ hρ
  obtain ⟨Je,Jr⟩:=kn_actual_native_cut_is_one_exact_shifted_cartesian_graph P ρ τ hρ
  have W:=kn_actual_original_exterior_cut_clock_smooth P ρ hρ
  have T:=kn_actual_real_cut_clock_temporal_in_original_BL P ρ hρ
  have V₀:=(kn_actual_original_native_BL_exterior_is_globally_hyperbolic P).2.2.2.1
  obtain ⟨C,HC⟩:=original_ambient_actual_temporal_graph_is_original_cut
    f h A (knActualNativeBLMetric P) (knActualNativeBLObserver P) g V J DJ G O L V₀
    w W T Conf τ j Js Ji Je Jr S₀
  have Eq:range C.inclusion=f '' {x:X|w x=τ}:=by rw [HC,range_comp,Jr]
  refine ⟨C,HC,Eq,?_⟩
  rw [Eq]
  exact original_actual_cut_same_exterior_level_has_no_edge_within_exterior f h w W.continuous τ

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_cartesian_cut_source_is_connected
#print axioms EMClassification.KNConverse.kn_actual_same_electrovac_admits_original_spacelike_native_cut
