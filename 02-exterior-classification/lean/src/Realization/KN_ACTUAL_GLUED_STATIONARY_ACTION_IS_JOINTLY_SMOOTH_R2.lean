import TOD2_REALIZATION_KN_ACTUAL_GLUED_STATIONARY_ACTION_R2
import TOD2_REALIZATION_KN_ACTUAL_BOTH_COLLARS_SMOOTH_GLUE_R6
import TOD2_REALIZATION_ACTUAL_GLUE_STATIONARY_ACTION_JOINT_SMOOTH_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_STATIONARY_TRANSLATION_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TO_BL_TWO_FIELDS_R5

/-! The actual complete stationary action on the original glued
KN exterior and signed physical collars is jointly smooth in
the very same installed real atlas; its components preserve
the five true tangent slots, hence both native tensors. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel

theorem kn_actual_complete_glued_stationary_action_is_smooth_on_original_physical_atlas
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalAllSignedTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ∀_:Bool,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (KNOriginalAttachedSignedSpace P lo hi hl hh):=
      originalGluedChartedSpace e
    let _ : ChartedSpace E (KNOriginalAttachedSignedSpace P lo hi hl hh):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun x:ℝ×KNOriginalAttachedSignedSpace P lo hi hl hh=>
        knOriginalAttachedStationaryShift P lo hi hl hh x.1 x.2) := by
  let X:=KNExteriorCarrier P
  let K:=KNSignedCollarCarrier lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let Ur:=knExteriorOpenRadial P
  let Uc:=knSignedOpenRadial lo hi
  let e:=knOriginalAllSignedTransitions P lo hi hl hh
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Bool,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : ∀_:Bool,IsManifold I ∞ (KNSignedCollarCarrier lo hi):=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀_:Bool,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=knOriginalExteriorTimeShift P
  let g:=fun _:Bool=>knOriginalCollarTimeShift lo hi
  have hE : ∀i t c,c∈(e i).source→(e i) (g i t c)=f t (e i c) :=
    fun i t c _=>kn_actual_collar_time_shift_commutes_transition P (knCollarSign i) lo hi hl hh t c
  have keep : ∀i t c,c∈(e i).source→g i t c∈(e i).source := fun _ _ _ h=>h
  have Fs : ContMDiff (RModel.prod STModel) STModel ∞ (fun a:ℝ×X=>f a.1 a.2) :=
    kn_actual_native_open_time_translation_is_jointly_smooth Ur
  have Gs (i:Bool) : ContMDiff (RModel.prod STModel) STModel ∞ (fun a:ℝ×K=>g i a.1 a.2) :=
    kn_actual_native_open_time_translation_is_jointly_smooth Uc
  have T := original_glued_model_action_jointly_smooth_in_same_published_atlas e knProductToPublishedModel
    (kn_actual_both_original_physical_collars_glue_smooth P lo hi hl hh) f g hE keep Fs Gs
  have R : (fun a:ℝ×Space e=>gluedStationaryEval e f g a.1 a.2)=
      (fun a:ℝ×Space e=>knOriginalAttachedStationaryShift P lo hi hl hh a.1 a.2) := by
    funext a
    rcases a with ⟨t,x|⟨i,⟨c,hc⟩⟩⟩
    · rfl
    · exact collarIncl_beyond e i (g i t c) (fun h=>hc h)
  exact R ▸ T

theorem kn_actual_collar_time_translation_preserves_same_native_metric_and_Faraday
    (P:Parameters) (ε Qe Qm:ℝ) (U:Opens ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(t:ℝ) (x:KNTrueOpenProduct U) (u v:TVec x),
      let f:=knActualNativeOpenTimeTranslation U t
      let D:=mfderiv STModel STModel f x
      knActualNativeSignedMetric P U ε (f x) (D u) (D v)=knActualNativeSignedMetric P U ε x u v ∧
      knActualNativeOpenFaraday P U Qe Qm (f x) (D u) (D v)=knActualNativeOpenFaraday P U Qe Qm x u v := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(t:ℝ) (x:KNTrueOpenProduct U) (u v:TVec x),_
  intro t x u v f D
  have ⟨G,F⟩:=kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns P U ε Qe Qm (f x) (D u) (D v)
  have ⟨Gx,Fx⟩:=kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns P U ε Qe Qm x u v
  have U₁:=kn_actual_native_open_translation_differential_preserves_its_five_physical_slots U t x u
  have V₁:=kn_actual_native_open_translation_differential_preserves_its_five_physical_slots U t x v
  rw [U₁,V₁] at G F
  exact ⟨G.trans Gx.symm,F.trans Fx.symm⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_complete_glued_stationary_action_is_smooth_on_original_physical_atlas
#print axioms EMClassification.KNConverse.kn_actual_collar_time_translation_preserves_same_native_metric_and_Faraday
