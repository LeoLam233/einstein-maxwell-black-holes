import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_ONLY_INGOING_NATIVE_ATLAS
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_NATIVE_PHYSICAL_ROOT_BARRIER_R5
import TOD2_REALIZATION_ACTUAL_CAUSAL_ARC_PULL_INSTALLED_EXACT_RANGE_R2
import TOD2_REALIZATION_ACTUAL_NO_RETURN_FORCES_REAL_CAUSAL_CONFINEMENT_R2
import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_INCLUSIONS_TRUE_DIFFERENTIAL

/-! No ambient future causal arc can return from the literal
single attached ingoing KN band to the original BL exterior. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_ingoing_ambient_causal_cannot_return
    (P:Parameters) (lo hi:ℝ) (lo0:0≤lo) (near:3*P.M/4≤lo) (far:hi≤outer P+1)
    (hl:lo<outer P) (hh:outer P<hi)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let U:=knSignedOpenRadial lo hi
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(g:MetricField (Space e)) (V:(x:Space e)→TVec x) (J:Unit→K→E≃L[ℝ]E) (W:(x:K)→TVec x),
      (∀i x,(J i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀i x u v,g (collarIncl e i x) (J i x u) (J i x v)=knActualNativeSignedMetric P U 1 x u v)→
      (∀i x,V (collarIncl e i x)=J i x (W x))→
      (∀x u,FutureCausal (knActualNativeSignedMetric P U 1) W x u↔
        FutureCausal (knActualNativeSignedMetric P U 1)
          (knActualNativeSignedObserver P lo hi 1 (by norm_num)) x u)→
      (∀x y,CausalPiece g V x y→y∈range (exteriorIncl e)→x∈range (exteriorIncl e))∧
      (∀p q:(range (exteriorIncl e):Set (Space e)),CausalReach g V p.val q.val→
        CausalIn g V (range (exteriorIncl e)) p q) := by
  intro U X K e
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : ∀_:Unit,IsManifold I ∞ K:=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : IsManifold I ∞ (Space e):=kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ K:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(g:MetricField (Space e)) (V:(x:Space e)→TVec x) (J:Unit→K→E≃L[ℝ]E) (W:(x:K)→TVec x),_
  intro g V J W DJ Q Z WF
  let f:=fun x:X=>x.2.1.val-outer P
  let r:=fun (_:Unit) (x:K)=>x.2.1.val-outer P
  have F (x:X):0<f x:=sub_pos.mpr x.2.1.property
  have Fc:Continuous f:=(continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const
  have Rc (i:Unit):Continuous (r i):=(continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const
  have eq (i:Unit) (x:K) (H:x∈(e i).source):f (e i x)=r i x :=
    congrArg (fun z:ℝ=>z-outer P) (kn_spherical_transition_same_original_radius
      P (knOriginalOnlyIngoingSign i) lo hi hl hh x H)
  have only (i:Unit) (x:K) (H:0<r i x):x∈(e i).source:=sub_pos.mp H
  have N := original_ingoing_attachment_causal_pieces_cannot_send_from_added_region e g V f r F Fc Rc eq only ?_
  · exact ⟨N,actual_ambient_causal_word_is_confined_if_physical_outside_cannot_return g V _ N⟩
  · intro γ i a b A B₀ ab C H room o
    let ι:=collarIncl e i
    let h:=original_collar_openEmbedding e i
    have hI : Icc a b⊆Icc (0:ℝ) 1:=fun s S=>⟨A.1.trans S.1,S.2.trans B₀.2⟩
    have hO : Ioo a b⊆Ioo (0:ℝ) 1:=fun s S=>⟨A.1.trans_lt S.1,S.2.trans_le B₀.2⟩
    let N₀ : KNUnitDirection:=⟨![0,0,1],by norm_num [spatialDot,Fin.sum_univ_three]⟩
    let _ : Nonempty K := ⟨(0,⟨outer P,⟨hl,hh⟩⟩,N₀)⟩
    have atlasRead (x:K) : installedOpenChart («E»:=E) ι h x∈atlas E (Space e) :=
      original_installed_open_chart_keeps_exact_linear_receiving_member knProductToPublishedModel _ h x
        (Or.inr ⟨⟨i,x⟩,rfl⟩)
    obtain ⟨c,G,Cp,ca⟩:=original_actual_causal_arc_pull_in_same_installed_physical_range
      ι h atlasRead (knActualNativeSignedMetric P U 1) W g V (J i) (DJ i) (Q i) (Z i)
      γ a b (C.mono hI) (fun s S=>H s (hO S)) room
    have R := kn_actual_same_native_causal_arc_preserves_both_strict_root_sides P lo hi 1
      (by norm_num) lo0 near far B c a b ab G
      (fun s S=>⟨(ca s S).1,(WF (c s) (velocity c s)).mp (ca s S).2⟩)
    have rc (s:ℝ) (X:s∈Icc a b) : gluedOriginalScalar e f r (γ s)=r i (c s) := by
      rw [←Cp s X]
      exact glued_original_scalar_reads_actual_collar e f r eq i (c s)
    have ra : (c a).2.1.val-outer P=0 := (rc a ⟨le_rfl,ab⟩).symm.trans o
    rw [rc b ⟨ab,le_rfl⟩]
    change (c b).2.1.val-outer P≤0
    exact (one_mul _).symm.trans_le (R.1 (by rw [ra,mul_zero]))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_ingoing_ambient_causal_cannot_return
