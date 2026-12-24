import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_PAIR_SAME_NATIVE_FUTURE_R6
import TOD2_REALIZATION_ACTUAL_GLUE_CONTINUOUS_DIRECTION_LINEAR_RECEIVING
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_INGOING_AMBIENT_NO_RETURN_R2

/-! One true continuous future direction in the actual ingoing
KN ambient, with the exact old cone and the exact complete
signed original cone, at and across the physical horizon. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel

theorem kn_actual_only_ingoing_original_glue_has_one_future_direction
    (P:Parameters) (lo hi ρ:ℝ) (ρ0:0<ρ) (lo0:0≤lo)
    (hl:lo<outer P) (hh:outer P<hi) (cap:outer P+2*ρ≤hi)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let U:=knSignedOpenRadial lo hi
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ∀_:Unit,ChartedSpace E K:=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(g:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLMetric P x u v)→
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=knActualNativeSignedMetric P U 1 x u v)→
      ∃(V:(x:Space e)→TVec x) (W:(x:K)→TVec x),ContinuousDirection V∧(∀x,g x (V x) (V x)<0)∧
        (∀i x,V (collarIncl e i x)=Jc i x (W x))∧
        (∀x u,FutureCausal g V (exteriorIncl e x) (Jx x u)↔
          FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) x u)∧
        (∀x u,FutureCausal (knActualNativeSignedMetric P U 1) W x u↔
          FutureCausal (knActualNativeSignedMetric P U 1) (knActualNativeSignedObserver P lo hi 1 (by norm_num)) x u) := by
  intro U X K e
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀_:Unit,ChartedSpace E K:=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : ∀_:Unit,IsManifold I ∞ K:=fun _=>kn_actual_signed_carrier_manifold lo hi
  have M:=kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(g:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),_
  intro g Jx Jc Dx Dc GX GC
  have Tr (i:Unit) : ContMDiffOn STModel STModel ∞ (e i) (e i).source :=
    (kn_actual_original_overlap_smooth_in_the_same_published_tangent_atlas P (knOriginalOnlyIngoingSign i) lo hi hl hh).1
  obtain ⟨Jx',Jc',Dx',Dc',C'⟩:=original_actual_glued_tangent_cocycle_from_written_transition
    knProductToPublishedModel e M Tr
  have xeq (x:X) (u:E):Jx' x u=Jx x u :=
    congrArg (fun L:E→L[ℝ]E=>L u) ((Dx' x).trans (Dx x).symm)
  have ceq (i:Unit) (x:K) (u:E):Jc' i x u=Jc i x u :=
    congrArg (fun L:E→L[ℝ]E=>L u) ((Dc' i x).trans (Dc i x).symm)
  have coc (i:Unit) (x:K) (C:x∈(e i).source) (u:E):
      Jc i x u=Jx (e i x) (mfderiv STModel STModel (e i) x u) :=
    (ceq i x u).symm.trans ((C' i x C u).trans (xeq (e i x) _))
  obtain ⟨v,W,VC,WC,H,v0,w0,VO,WN⟩:=kn_actual_single_ingoing_observers_same_true_overlap_and_future
    P lo hi ρ ρ0 lo0 hl hh cap B
  let V:=originalGluedContravariantOne e Jx Jc v (fun _=>W)
  have h (i:Unit) (x:K) (X:x∈(e i).source):mfderiv STModel STModel (e i) x (W x)=v (e i x) :=
    H x X
  have Vc := original_actual_glued_direction_is_continuous_after_one_global_linear_receiving
    knProductToPublishedModel e M Jx Jc v (fun _=>W) Dx Dc coc h VC (fun _=>WC)
  obtain ⟨VX,VW⟩:=original_glued_contravariant_one_reads_exactly_both_physical_pieces
    e Jx Jc (fun i x=>mfderiv STModel STModel (e i) x) v (fun _=>W) coc h
  have EX (x:X) : V (exteriorIncl e x)=Jx x (v x):=VX x
  refine ⟨V,W,Vc,?_,VW,?_,WN⟩
  · rintro (x|⟨i,⟨x,C⟩⟩)
    · change g (exteriorIncl e x) (V (exteriorIncl e x)) (V (exteriorIncl e x))<0
      rw [EX x,GX x (v x) (v x)]
      exact v0 x
    · have W₀:=GC i x (W x) (W x)
      have J : g (collarIncl e i x) (Jc i x (W x)) (Jc i x (W x))<0 :=
        W₀.trans_lt (w0 x)
      rw [←VW i x,collarIncl_beyond e i x C] at J
      exact J
  · intro x u
    have Q : FutureCausal g V (exteriorIncl e x) (Jx x u)↔
        FutureCausal (knActualNativeBLMetric P) v x u := by
      unfold FutureCausal
      rw [EX x,GX x u u,GX x u (v x)]
    exact Q.trans (VO x u)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_only_ingoing_original_glue_has_one_future_direction
