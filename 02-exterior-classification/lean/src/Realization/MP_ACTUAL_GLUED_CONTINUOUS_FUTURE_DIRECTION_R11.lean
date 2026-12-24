import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_OBSERVER_SAME_FUTURE_R9
import TOD2_REALIZATION_ACTUAL_GLUE_CONTINUOUS_NATIVE_DIRECTION_R4
import TOD2_REALIZATION_ACTUAL_GLUE_ALREADY_PUBLISHED_FOUR_AXIS_R3

/-! The whole original finite MP glued electrovac has one genuine
continuous time orientation whose full cone restricts to the old
Cartesian direction and each true native signed direction. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_ingress_one_time_direction_reads_every_native_future
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    IsManifold STModel ∞ (Space e)→
    ∀(g:MetricField (Space e)) (Jx:P.actualMPExteriorOpen→E≃L[ℝ]E) (Jc:∀i,K i→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀i x,x∈(e i).source→∀u,Jc i x u=Jx (e i x) (mfderiv STModel STModel (e i) x u))→
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=P.actualMPManifoldExteriorMetric x u v)→
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductMetric (U i) P i 1 x u v)→
      ∃V:(x:Space e)→TVec x,ContinuousDirection V∧(∀x,g x (V x) (V x)<0)∧
        (∀x,V (exteriorIncl e x)=Jx x (P.mpActualOriginalExteriorBlendedObserver B x))∧
        (∀i x,V (collarIncl e i x)=Jc i x (originalMPNativeCollarBlendedObserver (B.width i) (B.clock i) x))∧
        (∀x u,FutureCausal g V (exteriorIncl e x) (Jx x u)↔
          FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x u)∧
        (∀i x u,FutureCausal g V (collarIncl e i x) (Jc i x u)↔
          FutureCausal (mpActualSignedProductMetric (U i) P i 1)
            (mpActualNativeSignedObserver (-(B.width i)) (B.width i) 1 (B.clock i) (by norm_num)) x u) := by
  intro U K e
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change IsManifold STModel ∞ (Space e)→_
  intro L g Jx Jc dx dc coc Gx Gc
  let vx:=P.mpActualOriginalExteriorBlendedObserver B
  let vc:=fun i:Fin k=>originalMPNativeCollarBlendedObserver (B.width i) (B.clock i)
  let V:=originalGluedContravariantOne e Jx Jc vx vc
  have Vr (i:Fin k) (x:K i) (X:x∈(e i).source) :
      mfderiv STModel STModel (e i) x (vc i x)=vx (e i x) :=
    P.mp_actual_original_single_observer_overlap_genuine_tangent B i x X
  have Vc (i:Fin k) : ContinuousDirection (vc i):=
    (mp_actual_native_blended_observer_has_same_continuity_and_true_rows (B.width i) (B.clock i) (B.width_pos i)).1
  have cV := original_actual_glued_direction_is_continuous_on_same_native_atlas
    e L Jx Jc vx vc dx dc coc Vr (P.mp_actual_original_same_exterior_union_observer_continuous B) Vc
  obtain ⟨VX,VC⟩:=original_glued_contravariant_one_reads_exactly_both_physical_pieces
    e Jx Jc (fun i x=>mfderiv STModel STModel (e i) x) vx vc coc Vr
  have XX := P.mp_actual_original_exterior_blended_observer_preserves_same_future_cone B
  have CC (i:Fin k) := P.mp_actual_original_blended_signed_observer_keeps_the_same_full_future_cone B i
  have EX (x:P.actualMPExteriorOpen) : V (exteriorIncl e x)=Jx x (vx x):=VX x
  have EC (i:Fin k) (x:K i) : V (collarIncl e i x)=Jc i x (vc i x):=VC i x
  refine ⟨V,cV,?_,EX,EC,?_,?_⟩
  · rintro (x|⟨i,⟨x,h⟩⟩)
    · change g (exteriorIncl e x) (V (exteriorIncl e x)) (V (exteriorIncl e x))<0
      rw [EX x,Gx x (vx x) (vx x)]
      exact XX.1 x
    · have w:=Gc i x (vc i x) (vc i x)
      have C := (CC i).1 x
      have P₀ : g (collarIncl e i x) (Jc i x (vc i x)) (Jc i x (vc i x))<0 := by
        rw [w]
        exact C
      rw [←EC i x,collarIncl_beyond e i x h] at P₀
      exact P₀
  · intro x u
    have H : FutureCausal g V (exteriorIncl e x) (Jx x u) ↔
        FutureCausal P.actualMPManifoldExteriorMetric vx x u := by
      unfold FutureCausal
      rw [EX x,Gx x u u,Gx x u (vx x)]
    exact H.trans (XX.2 x u)
  · intro i x u
    have H : FutureCausal g V (collarIncl e i x) (Jc i x u) ↔
        FutureCausal (mpActualSignedProductMetric (U i) P i 1) (vc i) x u := by
      unfold FutureCausal
      rw [EC i x,Gc i x u u,Gc i x u (vc i x)]
    exact H.trans ((CC i).2.1 x u)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ingress_one_time_direction_reads_every_native_future
