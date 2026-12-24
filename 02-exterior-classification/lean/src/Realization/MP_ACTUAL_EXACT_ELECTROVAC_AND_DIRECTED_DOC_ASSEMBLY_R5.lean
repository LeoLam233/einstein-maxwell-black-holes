import TOD2_REALIZATION_MP_ACTUAL_WHOLE_GLUED_ORIGINAL_ELECTROVAC_R6
import TOD2_REALIZATION_MP_ACTUAL_GLUED_CONTINUOUS_FUTURE_DIRECTION_R11
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_GLUED_DOC_FROM_COFINAL_ACTUAL_TAIL_OWNS_D

/-! In the very same original finite MP ambient the one metric,
one Faraday field and one future direction give both physical native
cones, actual no-return, and the precise saturated DOC. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_ingress_same_physical_ambient_electrovac_and_DOC
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
    let D:=range (exteriorIncl e)
    ∃(g F:MetricField (Space e)) (V:(x:Space e)→TVec x)
      (J:P.actualMPExteriorOpen→E≃L[ℝ]E) (Jc:∀i,K i→E≃L[ℝ]E),
      T2Space (Space e)∧SecondCountableTopology (Space e)∧IsManifold STModel ∞ (Space e)∧
      SmoothTwoTensor g∧SmoothTwoTensor F∧IsAlternating F∧LorentzSignature g∧PhysicalEquations g F∧
      ContinuousDirection V∧(∀x,g x (V x) (V x)<0)∧
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)∧
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)∧
      (∀x u v,g (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)∧
      (∀x u v,F (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)∧
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductMetric (U i) P i 1 x u v)∧
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductFaraday (U i) P i 1 x u v)∧
      (∀x u,FutureCausal g V (exteriorIncl e x) (J x u)↔
          FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x u)∧
      (∀i x u,FutureCausal g V (collarIncl e i x) (Jc i x u)↔
          FutureCausal (mpActualSignedProductMetric (U i) P i 1)
            (mpActualNativeSignedObserver (-(B.width i)) (B.width i) 1 (B.clock i) (by norm_num)) x u)∧
      (∀x y,CausalPiece g V x y→y∈D→x∈D)∧
      (∀p q:D,CausalReach g V p.val q.val→CausalIn g V D p q)∧
      (∀(A:Set (Space e)) (R:ℝ),A⊆D→
        exteriorIncl e '' {z|R<‖normMPNativeSpatialProjection z.val‖}⊆saturation φ A→
          chronoPast g V (saturation φ A)=D∧DOC g V φ A=D) := by
  intro U K e
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  intro φ D
  obtain ⟨g,F,J,Jc,t2,sc,M,gS,FS,alt,sig,Eq,Dx,Dc,Gx,Fx,Gc,Fc⟩:=
    P.mp_actual_finite_native_ingress_has_one_exact_original_glued_electrovac
      B.maxWidth B.center_sep B.width B.clock B.width_pos B.width_le B.clock_pos B.polarAnchor (B.positiveSep P)
      B.physicalRoom
  have T (i:Fin k) : ContMDiffOn STModel STModel ∞ (e i) (e i).source :=
    P.mp_actual_native_signed_to_original_exterior_smoothOn i 1 (B.width i) (B.width_pos i)
      B.polarAnchor (B.positiveSep P i)
  obtain ⟨J',Jc',Dx',Dc',C'⟩:=original_actual_already_published_glued_tangent_cocycle e M T
  have xeq (x:P.actualMPExteriorOpen) (u:E):J' x u=J x u :=
    congrArg (fun A:E→L[ℝ]E=>A u) ((Dx' x).trans (Dx x).symm)
  have ceq (i:Fin k) (x:K i) (u:E):Jc' i x u=Jc i x u :=
    congrArg (fun A:E→L[ℝ]E=>A u) ((Dc' i x).trans (Dc i x).symm)
  have C (i:Fin k) (x:K i) (X:x∈(e i).source) (u:E) :
      Jc i x u=J (e i x) (mfderiv STModel STModel (e i) x u) := by
    exact (ceq i x u).symm.trans ((C' i x X u).trans (xeq (e i x) _))
  obtain ⟨V,VC,VN,_,VV,VX,VY⟩:=
    P.mp_actual_original_ingress_one_time_direction_reads_every_native_future B M g J Jc Dx Dc C Gx Gc
  obtain ⟨NR,conf⟩:=P.mp_actual_original_ingoing_ambient_causal_cannot_return B M g V Jc Dc Gc VV
  refine ⟨g,F,V,J,Jc,t2,sc,M,gS,FS,alt,sig,Eq,VC,VN,Dx,Dc,Gx,Fx,Gc,Fc,VX,VY,NR,conf,?_⟩
  exact fun A R=>P.mp_actual_original_ambient_Doc_from_cofinal_actual_tail_owns_exterior B R M g V J Jc Dx Dc Gx Gc VV VX A

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ingress_same_physical_ambient_electrovac_and_DOC
