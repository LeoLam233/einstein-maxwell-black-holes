
import TOD2_REALIZATION_KN_ACTUAL_EXACT_ELECTROVAC_AND_DIRECTED_DOC_ASSEMBLY_R3
import TOD2_REALIZATION_KN_ACTUAL_BOTH_NATIVE_STATIONARY_TWO_FIELDS_R2
import TOD2_REALIZATION_ACTUAL_FLOW_NATIVE_INTERTWINING_FIELDS_AND_GENERATOR_R2

/-! The same complete original ingoing action preserves both
original spacetime tensors, on both actual native chart types. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1910000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_ingress_two_fields_are_stationary
    (P:Parameters) (lo hi Qe Qm:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let φ:=knActualCanonicalSingleIngressFlow P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      knActualCarrierCharts (knSignedOpenRadial lo hi)
    let _ : ChartedSpace E (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    IsManifold STModel ∞ (Space e)→∀(g F:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLMetric P x u v)→
      (∀x u v,F (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLFaraday P Qe Qm x u v)→
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=
         knActualNativeSignedMetric P (knSignedOpenRadial lo hi) (knOriginalOnlyIngoingSign i) x u v)→
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=
         knActualNativeOpenFaraday P (knSignedOpenRadial lo hi) Qe Qm x u v)→
      StationaryTensor φ g∧StationaryTensor φ F := by
  intro X K e φ
  let U:=knSignedOpenRadial lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knExteriorOpenRadial P)):=knActualCarrierCharts (knExteriorOpenRadial P)
  let _ : ChartedSpace E (KNTrueOpenProduct (knExteriorOpenRadial P)):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : ∀_:Unit,IsManifold I ∞ K:=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  let _ : IsManifold STModel ∞ K:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change IsManifold STModel ∞ (Space e)→∀(g F:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),_
  intro M g F Jx Jc Dx Dc Gx Fx Gc Fc
  let _ : IsManifold STModel ∞ (Space e):=M
  let sx:=knActualNativeOpenTimeTranslation (knExteriorOpenRadial P)
  let sc:=knActualNativeOpenTimeTranslation U
  have S : ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>φ.eval z.1 z.2):=
    kn_actual_complete_ingoing_glued_stationary_action_is_smooth P lo hi hl hh
  have d (t:ℝ) : ContMDiff STModel STModel ∞ (φ.eval t):=S.comp (contMDiff_const.prodMk contMDiff_id)
  have xt (t:ℝ) : ContMDiff STModel STModel ∞ (sx t):=
    (kn_actual_native_open_time_translation_is_jointly_smooth (knExteriorOpenRadial P)).comp
      (contMDiff_const.prodMk contMDiff_id)
  have ct (t:ℝ) : ContMDiff STModel STModel ∞ (sc t):=
    (kn_actual_native_open_time_translation_is_jointly_smooth U).comp (contMDiff_const.prodMk contMDiff_id)
  have dx (x:X) : MDifferentiableAt STModel STModel (exteriorIncl e) x:=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) (exteriorIncl e)
      (original_exterior_openEmbedding e) x
      (original_installed_open_chart_keeps_exact_linear_receiving_member knProductToPublishedModel
        (exteriorIncl e) (original_exterior_openEmbedding e) x (Or.inl ⟨x,rfl⟩))).1.mdifferentiableAt (by simp)
  have dc (i:Unit) (x:K) : MDifferentiableAt STModel STModel (collarIncl e i) x:=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) (collarIncl e i)
      (original_collar_openEmbedding e i) x
      (original_installed_open_chart_keeps_exact_linear_receiving_member knProductToPublishedModel
        (collarIncl e i) (original_collar_openEmbedding e i) x (Or.inr ⟨⟨i,x⟩,rfl⟩))).1.mdifferentiableAt (by simp)
  have make (G:MetricField (Space e)) (G₀:MetricField X) (G₁:Unit→MetricField K)
      (R₀:∀x u v,G (exteriorIncl e x) (Jx x u) (Jx x v)=G₀ x u v)
      (R₁:∀i x u v,G (collarIncl e i x) (Jc i x u) (Jc i x v)=G₁ i x u v)
      (P₀:∀t (x:X) (u v:E),G₀ (sx t x) (mfderiv STModel STModel (sx t) x u)
        (mfderiv STModel STModel (sx t) x v)=G₀ x u v)
      (P₁:∀i t (x:K) (u v:E),G₁ i (sc t x) (mfderiv STModel STModel (sc t) x u)
        (mfderiv STModel STModel (sc t) x v)=G₁ i x u v) :
      StationaryTensor φ G := by
    intro t
    refine ⟨d t,?_⟩
    have dm (x:Space e):MDifferentiableAt STModel STModel (φ.eval t) x:=
      (d t).contMDiffAt.mdifferentiableAt (by simp)
    have L₀ (x:X) (u v:E) :=
      original_actual_flow_intertwining_preserves_native_covariant_field
        (exteriorIncl e) dx sx φ.eval t
        (fun _=>(xt t).contMDiffAt.mdifferentiableAt (by simp)) dm (fun _=>rfl) Jx Dx G₀ G R₀ (P₀ t) x u v
    have L₁ (i:Unit) (x:K) (u v:E) :=
      original_actual_flow_intertwining_preserves_native_covariant_field
        (collarIncl e i) (dc i) sc φ.eval t
        (fun _=>(ct t).contMDiffAt.mdifferentiableAt (by simp)) dm
        (kn_actual_ingoing_glued_stationary_reads_true_collar P lo hi hl hh t i)
        (Jc i) (Dc i) (G₁ i) G (R₁ i) (P₁ i t) x u v
    rintro (x|⟨i,⟨x,X⟩⟩) u v
    · exact (L₀ x u v).symm
    · let y:Space e:=Sum.inr ⟨i,⟨x,X⟩⟩
      have H : collarIncl e i x=y:=collarIncl_beyond e i x X
      let eq : Space e→Prop:=fun z=>G z u v=G (φ.eval t z)
        (mfderiv STModel STModel (φ.eval t) z u) (mfderiv STModel STModel (φ.eval t) z v)
      exact (congrArg eq H).mp (L₁ i x u v).symm
  exact ⟨make g (knActualNativeBLMetric P) (fun i=>knActualNativeSignedMetric P U (knOriginalOnlyIngoingSign i)) Gx Gc
    (fun t x u v=>(kn_actual_original_BL_two_fields_preserved_by_true_time_translation P Qe Qm t x u v).1)
    (fun i t x u v=>(kn_actual_native_open_two_fields_preserved_by_true_time_translation P U
      (knOriginalOnlyIngoingSign i) Qe Qm t x u v).1),
    make F (knActualNativeBLFaraday P Qe Qm) (fun _=>knActualNativeOpenFaraday P U Qe Qm) Fx Fc
    (fun t x u v=>(kn_actual_original_BL_two_fields_preserved_by_true_time_translation P Qe Qm t x u v).2)
    (fun i t x u v=>(kn_actual_native_open_two_fields_preserved_by_true_time_translation P U
      (knOriginalOnlyIngoingSign i) Qe Qm t x u v).2)⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_ingress_two_fields_are_stationary
