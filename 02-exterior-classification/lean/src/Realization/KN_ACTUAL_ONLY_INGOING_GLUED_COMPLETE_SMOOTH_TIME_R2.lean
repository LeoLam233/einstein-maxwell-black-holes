import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_ONLY_INGOING_NATIVE_ATLAS
import TOD2_REALIZATION_KN_ACTUAL_GLUED_STATIONARY_ACTION_IS_JOINTLY_SMOOTH_R2

/-! Complete jointly smooth stationary time in the unchanged
original single ingoing KN realization. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
local notation "E" => SpaceTimeModel

abbrev KNOriginalOnlyIngoingAttachedSpace (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :=
  Space (knOriginalOnlyIngoingTransitions P lo hi hl hh)

def knOriginalOnlyIngoingStationaryShift
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (t:ℝ) :
    KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh→KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh
  | Sum.inl x => Sum.inl (knOriginalExteriorTimeShift P t x)
  | Sum.inr ⟨i,⟨c,h⟩⟩ => Sum.inr ⟨i,⟨knOriginalCollarTimeShift lo hi t c,h⟩⟩

theorem kn_actual_ingoing_glued_stationary_reads_exterior
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (t:ℝ)
    (x:KNExteriorCarrier P) :
    knOriginalOnlyIngoingStationaryShift P lo hi hl hh t
      (exteriorIncl (knOriginalOnlyIngoingTransitions P lo hi hl hh) x)=
    exteriorIncl (knOriginalOnlyIngoingTransitions P lo hi hl hh) (knOriginalExteriorTimeShift P t x) := rfl

theorem kn_actual_ingoing_glued_stationary_reads_true_collar
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (t:ℝ) (i:Unit)
    (c:KNSignedCollarCarrier lo hi) :
    knOriginalOnlyIngoingStationaryShift P lo hi hl hh t
      (collarIncl (knOriginalOnlyIngoingTransitions P lo hi hl hh) i c)=
    collarIncl (knOriginalOnlyIngoingTransitions P lo hi hl hh) i (knOriginalCollarTimeShift lo hi t c) := by
  let e := knOriginalOnlyIngoingTransitions P lo hi hl hh
  let d := knOriginalCollarTimeShift lo hi t c
  have D : d∈(e i).source ↔ c∈(e i).source := Iff.rfl
  by_cases h:c∈(e i).source
  · rw [collarIncl_agrees e i c h,collarIncl_agrees e i d (D.2 h),
      kn_actual_ingoing_glued_stationary_reads_exterior]
    exact congrArg (exteriorIncl e) (kn_actual_collar_time_shift_commutes_transition P
      (knOriginalOnlyIngoingSign i) lo hi hl hh t c).symm
  · rw [collarIncl_beyond e i c h,collarIncl_beyond e i d (fun hn=>h (D.1 hn))]
    rfl

theorem kn_actual_ingoing_glued_stationary_all_real_group
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (t u:ℝ) (x:KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh) :
    let φ := knOriginalOnlyIngoingStationaryShift P lo hi hl hh
    φ 0 x=x ∧ φ t (φ u x)=φ (u+t) x := by
  obtain (a|⟨i,⟨b,h⟩⟩) := x
  · refine ⟨congrArg Sum.inl ?_,congrArg Sum.inl ?_⟩
    · simp [knOriginalExteriorTimeShift]
    · simp [knOriginalExteriorTimeShift,add_assoc]
  · constructor
    · have eq : knOriginalCollarTimeShift lo hi 0 b=b := by
        rcases b with ⟨z,w⟩
        simp [knOriginalCollarTimeShift]
      apply congrArg Sum.inr
      exact (Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq (Subtype.ext eq)⟩)
    · have eq : knOriginalCollarTimeShift lo hi t (knOriginalCollarTimeShift lo hi u b)=
          knOriginalCollarTimeShift lo hi (u+t) b := by
        rcases b with ⟨z,w⟩
        simp [knOriginalCollarTimeShift,add_assoc]
      apply congrArg Sum.inr
      exact (Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq (Subtype.ext eq)⟩)


theorem kn_actual_complete_ingoing_glued_stationary_action_is_smooth
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh):=
      originalGluedChartedSpace e
    let _ : ChartedSpace E (KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun x:ℝ×KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh=>
        knOriginalOnlyIngoingStationaryShift P lo hi hl hh x.1 x.2) := by
  let X:=KNExteriorCarrier P
  let K:=KNSignedCollarCarrier lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let Ur:=knExteriorOpenRadial P
  let Uc:=knSignedOpenRadial lo hi
  let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : ∀_:Unit,IsManifold I ∞ (KNSignedCollarCarrier lo hi):=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=knOriginalExteriorTimeShift P
  let g:=fun _:Unit=>knOriginalCollarTimeShift lo hi
  have hE : ∀i t c,c∈(e i).source→(e i) (g i t c)=f t (e i c) :=
    fun i t c _=>kn_actual_collar_time_shift_commutes_transition P (knOriginalOnlyIngoingSign i) lo hi hl hh t c
  have keep : ∀i t c,c∈(e i).source→g i t c∈(e i).source := fun _ _ _ h=>h
  have Fs : ContMDiff (RModel.prod STModel) STModel ∞ (fun a:ℝ×X=>f a.1 a.2) :=
    kn_actual_native_open_time_translation_is_jointly_smooth Ur
  have Gs (i:Unit) : ContMDiff (RModel.prod STModel) STModel ∞ (fun a:ℝ×K=>g i a.1 a.2) :=
    kn_actual_native_open_time_translation_is_jointly_smooth Uc
  have T := original_glued_model_action_jointly_smooth_in_same_published_atlas e knProductToPublishedModel
    (kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh) f g hE keep Fs Gs
  have R : (fun a:ℝ×Space e=>gluedStationaryEval e f g a.1 a.2)=
      (fun a:ℝ×Space e=>knOriginalOnlyIngoingStationaryShift P lo hi hl hh a.1 a.2) := by
    funext a
    rcases a with ⟨t,x|⟨i,⟨c,hc⟩⟩⟩
    · rfl
    · exact collarIncl_beyond e i (g i t c) (fun h=>hc h)
  exact R ▸ T

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_ingoing_glued_stationary_reads_true_collar
#print axioms EMClassification.KNConverse.kn_actual_ingoing_glued_stationary_all_real_group
#print axioms EMClassification.KNConverse.kn_actual_complete_ingoing_glued_stationary_action_is_smooth
