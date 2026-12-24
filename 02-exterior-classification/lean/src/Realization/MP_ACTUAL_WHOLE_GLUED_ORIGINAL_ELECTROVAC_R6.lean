import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_ORIGINAL_ATLAS_SMOOTH_MANIFOLD_R7
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_OVERLAP_NATIVE_BOTH_FIELDS_R5
import TOD2_REALIZATION_MP_ACTUAL_EACH_ORIGINAL_PUNCTURE_SMOOTH_ROOT_ELECTROVAC_R2
import TOD2_REALIZATION_ACTUAL_GLUE_ALREADY_PUBLISHED_FOUR_AXIS_R3
import TOD2_REALIZATION_ACTUAL_GLUE_SAME_NATIVE_LORENTZ_SIGNATURE_R2

/-! A single genuine smooth Lorentz electrovacuum on the actual
original finite ingoing MP attachment. Both tensor fields have the
same Cartesian and signed root faces on their original inclusions. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_finite_native_ingress_has_one_exact_original_glued_electrovac
    (P:MPCenters k) (δ:ℝ) (D:∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖)
    (w C:Fin k→ℝ) (p:∀i,0<w i) (W:∀i,w i≤δ) (c:∀i,0<C i) (n:KNUnitDirection)
    (sep:∀(i:Fin k) (r:ℝ),r∈Ioo (0:ℝ) (w i)→
      ∀n:KNUnitDirection,∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j)
    (H:∀i (r:ℝ) (n:KNUnitDirection),|r|<w i→
      let x:=(r,n.val)
      let v:KNModelVelocity:=((C i,-1),0)
      (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) ∧
      0<P.mpSignedCollarDenominator i x∧
      P.mpActualSignedNativeMetric i 1 x v v<0∧
      P.mpActualSignedNativeMetric i 1 x v ((1,0),0)<0∧
      0<P.mpActualSignedRadialKernelCoefficient i 1 (C i) x) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(w i)) (w i)
    let K:=fun i:Fin k=>MPActualSignedCollar (w i)
    let e:=P.mpActualFiniteIngoingTransitions w p n sep
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    ∃(g F:MetricField (Space e)) (Jx:P.actualMPExteriorOpen→E≃L[ℝ]E) (Jc:∀i,K i→E≃L[ℝ]E),
      T2Space (Space e)∧SecondCountableTopology (Space e)∧IsManifold STModel ∞ (Space e)∧
      SmoothTwoTensor g∧SmoothTwoTensor F∧IsAlternating F∧LorentzSignature g∧PhysicalEquations g F∧
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)∧
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)∧
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=P.actualMPManifoldExteriorMetric x u v)∧
      (∀x u v,F (exteriorIncl e x) (Jx x u) (Jx x v)=P.actualMPManifoldExteriorFaraday x u v)∧
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductMetric (U i) P i 1 x u v)∧
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductFaraday (U i) P i 1 x u v) := by
  intro U K e
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change ∃(g F:MetricField (Space e)) (Jx:P.actualMPExteriorOpen→E≃L[ℝ]E) (Jc:∀i,K i→E≃L[ℝ]E),_
  obtain ⟨t2,sc,smooth⟩:=P.mp_actual_finite_same_ingoing_atlas_gives_original_smooth_manifold
    δ D w p W n sep
  have Tr (i:Fin k) : ContMDiffOn STModel STModel ∞ (e i) (e i).source :=
    P.mp_actual_native_signed_to_original_exterior_smoothOn i 1 (w i) (p i) n (sep i)
  obtain ⟨Jx,Jc,Dx,Dc,coc⟩:=original_actual_already_published_glued_tangent_cocycle e smooth Tr
  let gx:=P.actualMPManifoldExteriorMetric
  let fx:=P.actualMPManifoldExteriorFaraday
  let gc:=fun i:Fin k=>mpActualSignedProductMetric (U i) P i 1
  let fc:=fun i:Fin k=>mpActualSignedProductFaraday (U i) P i 1
  let L:=fun (i:Fin k) (x:K i)=>mfderiv STModel STModel (e i) x
  have iso (i:Fin k) (x:K i) (X:x∈(e i).source) (u v:E) :
      gx (e i x) (L i x u) (L i x v)=gc i x u v∧
      fx (e i x) (L i x u) (L i x v)=fc i x u v :=
    P.mp_actual_both_original_native_fields_agree_on_same_physical_overlap
      i 1 (w i) (by norm_num) (p i) n (sep i) (fun r m J=>(H i r m J).2.1) x X u v
  let G:=originalGluedMetricField e Jx Jc gx gc
  let F:=originalGluedMetricField e Jx Jc fx fc
  have Lx : LorentzSignature gx:=P.actual_mp_manifold_ext_same_observer_signature_and_contraction.1
  have Lc (i:Fin k) : LorentzSignature (gc i) :=
    (P.mp_actual_signed_product_same_Lorentz_field_has_original_future_cone i 1 (C i) (w i)
      (by norm_num) (c i) (fun r m J=>(H i r m J).2)).1
  obtain ⟨gxS,fxS⟩:=P.actual_mp_manifold_ext_smooth_true_fields
  have S (i:Fin k) := P.mp_actual_signed_whole_native_product_is_same_physical_electrovac
    i 1 (w i) (by norm_num) (p i) (fun r m J=>⟨(H i r m J).1,(H i r m J).2.1⟩) (Lc i)
  have GS := original_glued_already_published_bundled_tensor_is_smooth e smooth gx gc
    gxS (fun i=>(S i).1) Jx Jc Dx Dc coc (fun i x X u v=>(iso i x X u v).1)
  have FS := original_glued_already_published_bundled_tensor_is_smooth e smooth fx fc
    fxS (fun i=>(S i).2.1) Jx Jc Dx Dc coc (fun i x X u v=>(iso i x X u v).2)
  obtain ⟨GR,GK⟩:=original_glued_bundled_metricField_exact_physical_component e Jx Jc L gx gc
    coc (fun i x X u v=>(iso i x X u v).1)
  obtain ⟨FR,FK⟩:=original_glued_bundled_metricField_exact_physical_component e Jx Jc L fx fc
    coc (fun i x X u v=>(iso i x X u v).2)
  have gl := original_glued_lorentz_signature_from_same_physical_tangent_equivalences
    e gx gc G Jx Jc GR GK Lx Lc
  have Eq := original_glued_already_published_fields_satisfy_same_native_equations e smooth gx fx gc fc G F
    Jx Jc Dx Dc GR FR GK FK P.actual_mp_manifold_ext_original_equations (fun i=>(S i).2.2)
  have A := original_glued_bundled_same_Faraday_is_alternating e Jx Jc fx fc
    (fun x u=>by
      change chartB P.actualMPFullNativeFaraday x.val u u=0
      rw [P.actual_mp_cartesian_original_Faraday_bilinear]
      simp [maxwell])
    (fun i x u=>by
      change mpActualSignedProductFaraday (U i) P i 1 x u u=0
      rw [(mp_actual_signed_product_two_fields_are_same_true_tangent_words (U i) P i 1 x u u).2]
      simp [mpActualSignedNativeFaraday])
  exact ⟨G,F,Jx,Jc,t2,sc,smooth,GS,FS,A,gl,Eq,Dx,Dc,GR,FR,GK,FK⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_finite_native_ingress_has_one_exact_original_glued_electrovac
