import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_NATIVE_JOINT_STATIONARY_FLOW
import TOD2_REALIZATION_MP_ACTUAL_SAME_NATIVE_TIME_ACTION_ON_OVERLAP_R3
import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_ORIGINAL_ATLAS_SMOOTH_MANIFOLD_R7
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_NATIVE_STATIONARY_CARTESIAN_PRODUCT

/-! The actual original complete MP stationary flow uses the same
true exterior and the same finite puncture collars and is jointly
smooth through their literally installed native ST atlas. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

abbrev mpActualOriginalNativeCollarTime (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (i:Fin k) :=
  knActualNativeOpenTimeTranslation (knSignedOpenRadial (-(B.width i)) (B.width i))

theorem mp_actual_original_native_glued_flow_group (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let e:=B.transitions P
    let f:=P.mpActualNativeCartesianTimeTranslation
    let g:=P.mpActualOriginalNativeCollarTime B
    let φ:=gluedStationaryEval e f g
    (∀x,φ 0 x=x)∧(∀t s x,φ (t+s) x=φ t (φ s x)) := by
  let e:=B.transitions P
  let f:=P.mpActualNativeCartesianTimeTranslation
  let g:=P.mpActualOriginalNativeCollarTime B
  have ⟨H,K⟩:=P.mp_actual_original_MP_attachment_time_shifts_commute_on_true_overlap B
  have F0 (x:P.actualMPExteriorOpen):f 0 x=x := by
    apply Subtype.ext
    change (0:ℝ) • eAxis 0+x.val=x.val
    rw [zero_smul,zero_add]
  have Fa (t s:ℝ) (x:P.actualMPExteriorOpen):f (t+s) x=f t (f s x) := by
    apply Subtype.ext
    change (t+s) • eAxis 0+x.val=t • eAxis 0+(s • eAxis 0+x.val)
    rw [add_smul,add_assoc]
  have G0 (i:Fin k) (x:MPActualSignedCollar (B.width i)):g i 0 x=x := by
    change (x.1+0,x.2)=x
    rw [add_zero]
  have Ga (i:Fin k) (t s:ℝ) (x:MPActualSignedCollar (B.width i)):g i (t+s) x=g i t (g i s x) := by
    change (x.1+(t+s),x.2)=((x.1+s)+t,x.2)
    exact congrArg (fun b:ℝ=>(b,x.2)) (by ring)
  exact original_glued_stationary_flow_has_all_real_times e f g K H F0 Fa G0 Ga

def mpActualOriginalNativeGluedStationaryFlow (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    StationaryFlow (Space (B.transitions P)) where
  eval := gluedStationaryEval (B.transitions P) P.mpActualNativeCartesianTimeTranslation
    (P.mpActualOriginalNativeCollarTime B)
  zero := (P.mp_actual_original_native_glued_flow_group B).1
  add := (P.mp_actual_original_native_glued_flow_group B).2

theorem mp_actual_original_native_glued_flow_reads_same_true_collars
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (i:Fin k) (t:ℝ) (x:MPActualSignedCollar (B.width i)) :
    (P.mpActualOriginalNativeGluedStationaryFlow B).eval t (collarIncl (B.transitions P) i x)=
      collarIncl (B.transitions P) i (P.mpActualOriginalNativeCollarTime B i t x) := by
  have ⟨H,K⟩:=P.mp_actual_original_MP_attachment_time_shifts_commute_on_true_overlap B
  exact original_glued_stationary_flow_reads_collar (B.transitions P)
    P.mpActualNativeCartesianTimeTranslation (P.mpActualOriginalNativeCollarTime B) K H i t x

theorem mp_actual_original_native_glued_flow_is_jointly_smooth
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun z:ℝ×Space e=>(P.mpActualOriginalNativeGluedStationaryFlow B).eval z.1 z.2) := by
  intro U K e
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  have ⟨_,_,smooth⟩ := P.mp_actual_finite_same_ingoing_atlas_gives_original_smooth_manifold
    B.maxWidth B.center_sep B.width B.width_pos B.width_le B.polarAnchor (B.positiveSep P)
  have ⟨H,Q⟩:=P.mp_actual_original_MP_attachment_time_shifts_commute_on_true_overlap B
  change ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>
    gluedStationaryEval e P.mpActualNativeCartesianTimeTranslation (P.mpActualOriginalNativeCollarTime B) z.1 z.2)
  exact original_actual_already_ST_glued_action_jointly_smooth e smooth
    P.mpActualNativeCartesianTimeTranslation (P.mpActualOriginalNativeCollarTime B) Q H
    P.mp_actual_original_Cartesian_time_shift_is_jointly_smooth
    (fun i=>kn_actual_native_open_time_translation_is_jointly_smooth (U i))

theorem mp_actual_original_glued_stationary_flow_reads_cartesian_product
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (t:ℝ) (x:ℝ×P.Exterior) :
    (P.mpActualOriginalNativeGluedStationaryFlow B).eval t
      (exteriorIncl (B.transitions P) (P.mpActualOriginalNativeCartesianStationaryProduct x))=
    exteriorIncl (B.transitions P) (P.mpActualOriginalNativeCartesianStationaryProduct (t+x.1,x.2)) := by
  apply congrArg (exteriorIncl (B.transitions P))
  exact P.mp_actual_original_native_product_true_time_action t x

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mpActualOriginalNativeGluedStationaryFlow
#print axioms EMClassification.MPCenters.mp_actual_original_native_glued_flow_reads_same_true_collars
#print axioms EMClassification.MPCenters.mp_actual_original_native_glued_flow_is_jointly_smooth
#print axioms EMClassification.MPCenters.mp_actual_original_glued_stationary_flow_reads_cartesian_product
