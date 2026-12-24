import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TO_BL_TWO_FIELDS_R5
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_ONLY_INGOING_NATIVE_ATLAS
import TOD2_REALIZATION_ACTUAL_GLUE_SAME_BUNDLED_FIELDS_SMOOTH_R5
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_SMOOTH_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_FARADAY_SMOOTH
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_SMOOTH_METRIC_R9
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_SMOOTH

/-! The original BL exterior and the single original ingoing Kerr-Newman collar
now carry a single exact smooth metric and two-form on the original
glued manifold. All chart injections retain their original tangent
identifications, including at the poles and outer roots. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "E" => SpaceTimeModel

theorem kn_actual_only_ingoing_KN_carries_same_smooth_native_metric_and_Faraday
    (P:Parameters) (lo hi Qe Qm:ℝ) (lo0:0≤lo) (hl:lo<outer P) (hh:outer P<hi) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      knActualCarrierCharts (knSignedOpenRadial lo hi)
    let _ : ChartedSpace E (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃(g F:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)∧
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)∧
      SmoothTwoTensor g∧SmoothTwoTensor F∧IsAlternating F∧
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLMetric P x u v)∧
      (∀x u v,F (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLFaraday P Qe Qm x u v)∧
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=
        knActualNativeSignedMetric P (knSignedOpenRadial lo hi) (knOriginalOnlyIngoingSign i) x u v)∧
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=
        knActualNativeOpenFaraday P (knSignedOpenRadial lo hi) Qe Qm x u v) := by
  let X:=KNExteriorCarrier P
  let K:=KNSignedCollarCarrier lo hi
  let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
  let U:=knSignedOpenRadial lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : ∀_:Unit,IsManifold I ∞ (KNSignedCollarCarrier lo hi):=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  let _ : IsManifold STModel ∞ K:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold I ∞ (KNTrueOpenProduct U):=kn_actual_original_carrier_smooth U
  let _ : IsManifold STModel ∞ (KNTrueOpenProduct U):=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let exg:=knActualNativeBLMetric P
  let exF:=knActualNativeBLFaraday P Qe Qm
  let cg:=fun i:Unit=>knActualNativeSignedMetric P U (knOriginalOnlyIngoingSign i)
  let cF:=fun _:Unit=>knActualNativeOpenFaraday P U Qe Qm
  have smooth := kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh
  have Tr (i:Unit) : ContMDiffOn STModel STModel ∞ (e i) (e i).source :=
    (kn_actual_original_overlap_smooth_in_the_same_published_tangent_atlas P (knOriginalOnlyIngoingSign i) lo hi hl hh).1
  obtain ⟨Jx,Jc,Xj,Cj,coc⟩:=original_actual_glued_tangent_cocycle_from_written_transition
    knProductToPublishedModel e smooth Tr
  let D:=fun (i:Unit) (x:K)=>mfderiv STModel STModel (e i) x
  have iso (i:Unit) (c:K) (C:c∈(e i).source) (u v:E) :
      exg (e i c) (D i c u) (D i c v)=cg i c u v∧
      exF (e i c) (D i c u) (D i c v)=cF i c u v := by
    have eps : (knOriginalOnlyIngoingSign i)^2=1 := by cases i; norm_num [knOriginalOnlyIngoingSign]
    exact kn_actual_native_signed_and_BL_two_fields_pull_exactly_on_original_overlap
      P (knOriginalOnlyIngoingSign i) lo hi Qe Qm hl hh eps c C u v
  let g:=originalGluedMetricField e Jx Jc exg cg
  let F:=originalGluedMetricField e Jx Jc exF cF
  have Gx := kn_actual_native_BL_metric_is_smooth_in_every_ambient_chart P
    (kn_actual_native_observations_smooth_in_published_atlas P)
  have Fx := kn_actual_original_BL_native_faraday_is_smooth P
    (kn_actual_native_observations_smooth_in_published_atlas P) Qe Qm
  have R (r:U) : 0<r.val := lo0.trans_lt r.property.1
  have Gc (i:Unit) := kn_actual_native_signed_metric_is_smooth_in_every_ambient_chart P U
    (knOriginalOnlyIngoingSign i) (kn_actual_open_product_observations_smooth_in_same_atlas U) R
  have Fc (i:Unit) : SmoothTwoTensor (cF i) :=
    kn_actual_original_signed_native_faraday_is_smooth P U
      (kn_actual_open_product_observations_smooth_in_same_atlas U) R Qe Qm
  have gs := original_glued_bundled_same_tensor_is_smooth_in_actual_preferred_charts
    knProductToPublishedModel e smooth exg cg Gx Gc Jx Jc Xj Cj coc (fun i c C u v=>(iso i c C u v).1)
  have fs := original_glued_bundled_same_tensor_is_smooth_in_actual_preferred_charts
    knProductToPublishedModel e smooth exF cF Fx Fc Jx Jc Xj Cj coc (fun i c C u v=>(iso i c C u v).2)
  obtain ⟨gx,gc⟩:=original_glued_bundled_metricField_exact_physical_component e Jx Jc D
    exg cg coc (fun i c C u v=>(iso i c C u v).1)
  obtain ⟨fx,fc⟩:=original_glued_bundled_metricField_exact_physical_component e Jx Jc D
    exF cF coc (fun i c C u v=>(iso i c C u v).2)
  have fa := original_glued_bundled_same_Faraday_is_alternating e Jx Jc exF cF
    (kn_actual_native_BL_Faraday_is_alternating P Qe Qm)
    (fun _=>kn_actual_native_signed_Faraday_actual_alternating P U Qe Qm)
  exact ⟨g,F,Jx,Jc,Xj,Cj,gs,fs,fa,gx,fx,gc,fc⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_only_ingoing_KN_carries_same_smooth_native_metric_and_Faraday
