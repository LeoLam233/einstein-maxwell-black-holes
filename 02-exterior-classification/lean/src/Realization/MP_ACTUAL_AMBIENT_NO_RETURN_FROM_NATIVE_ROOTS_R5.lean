import TOD2_REALIZATION_ACTUAL_CAUSAL_ARC_PULL_INSTALLED_EXACT_RANGE_R2
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_BLENDED_OBSERVER_FUTURE_R6
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_INGOING_CAUSAL_ARC_ROOT_BARRIER_R3
import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_RADIUS_GLOBAL_SCALAR_R4

/-! From the actual finite MP ambient with its exact physical
pullback, no genuine future causal arc can cross from an ingoing
attached interior or its root back into the original exterior. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_ingoing_ambient_causal_cannot_return
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    IsManifold STModel ∞ (Space e)→
    ∀(g:MetricField (Space e)) (V:(x:Space e)→TVec x) (J:∀i,K i→E≃L[ℝ]E),
      (∀i x,(J i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀i x u v,g (collarIncl e i x) (J i x u) (J i x v)=mpActualSignedProductMetric (U i) P i 1 x u v)→
      (∀i x,V (collarIncl e i x)=J i x (originalMPNativeCollarBlendedObserver (B.width i) (B.clock i) x))→
      (∀x y,CausalPiece g V x y→y∈range (exteriorIncl e)→x∈range (exteriorIncl e)) ∧
      (∀p q:(range (exteriorIncl e):Set (Space e)),CausalReach g V p.val q.val→
        CausalIn g V (range (exteriorIncl e)) p q) := by
  intro U K e
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change IsManifold STModel ∞ (Space e)→_
  intro S g V J DJ Q Z
  let _ : IsManifold STModel ∞ (Space e):=S
  obtain ⟨f,Fc,F,agrees⟩:=P.mp_actual_one_exterior_radius_reads_each_genuine_ingoing_overlap
    B.maxWidth B.center_sep B.maxWidth_le_one B.width B.width_pos B.width_le B.polarAnchor (B.positiveSep P)
  let r:=fun (i:Fin k) (x:K i)=>x.2.1.val
  have Rc (i:Fin k):Continuous (r i):=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have only (i:Fin k) (x:K i):0<r i x→x∈(e i).source := fun p=>p
  have N := original_ingoing_attachment_causal_pieces_cannot_send_from_added_region
    e g V f r F Fc Rc agrees only ?_
  · exact ⟨N,actual_ambient_causal_word_is_confined_if_physical_outside_cannot_return g V _ N⟩
  · intro γ i a b A B₀ ab C H room o
    let g₀:=mpActualSignedProductMetric (U i) P i 1
    let v₀:=originalMPNativeCollarBlendedObserver (B.width i) (B.clock i)
    let ι:=collarIncl e i
    let h:=original_collar_openEmbedding e i
    have hI : Icc a b⊆Icc (0:ℝ) 1 := fun s S=>⟨A.1.trans S.1,S.2.trans B₀.2⟩
    have hO : Ioo a b⊆Ioo (0:ℝ) 1:=fun s S=>⟨A.1.trans_lt S.1,S.2.trans_le B₀.2⟩
    let _ : Nonempty (K i) := ⟨(0,⟨0,⟨neg_lt_zero.mpr (B.width_pos i),B.width_pos i⟩⟩,B.polarAnchor)⟩
    have atlasRead (x:K i) : installedOpenChart («E» := E) ι h x∈atlas E (Space e) :=
      Or.inr ⟨⟨i,x⟩,rfl⟩
    obtain ⟨c,G,Cp,ca⟩:=original_actual_causal_arc_pull_in_same_installed_physical_range
      ι h atlasRead g₀ v₀ g V (J i) (DJ i) (Q i) (Z i) γ a b (C.mono hI) (fun s G=>H s (hO G)) room
    have CA (s:ℝ) (X:s∈Ioo a b) := (ca s X).1
    have CB (s:ℝ) (X:s∈Ioo a b) := (P.mp_actual_original_blended_signed_observer_keeps_the_same_full_future_cone B i).2.1
      (c s) (velocity c s) |>.mp (ca s X).2
    have R₀ := P.mp_actual_original_ingoing_native_arc_preserves_actual_root_side i (B.clock i) (B.width i)
      (B.clock_pos i) (fun t n I=>(B.physicalRoom i t n I).2) (B.radialRate i)
      c a b ab G (fun s X=>⟨CA s X,CB s X⟩)
    have rc (s:ℝ) (X:s∈Icc a b) : gluedOriginalScalar e f r (γ s)=r i (c s) := by
      rw [←Cp s X]
      exact glued_original_scalar_reads_actual_collar e f r agrees i (c s)
    have ra : (c a).2.1.val=0 := (rc a ⟨le_rfl,ab⟩).symm.trans o
    rw [rc b ⟨ab,le_rfl⟩]
    exact R₀.1 ra.le

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ingoing_ambient_causal_cannot_return
