import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_WHOLE_ORIGINAL_PHYSICAL_ELECTROVAC_R3
import TOD2_REALIZATION_KN_ACTUAL_GLUED_ONE_INGOING_FUTURE_DIRECTION_R4
import TOD2_REALIZATION_KN_ACTUAL_INGOING_DOC_FROM_SAME_COFINAL_TUBE
import TOD2_REALIZATION_ACTUAL_FLOW_TRUE_COMPLETE_GENERATOR_FROM_JOINT_R3

/-! The same full physical KN model, with its one true ingress,
has one ambient electrovac, one oriented cone, one complete
stationary generator and its literal DOC of the chosen far tail. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel

def knActualCanonicalSingleIngressFlow
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    StationaryFlow (KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh) where
  eval:=knOriginalOnlyIngoingStationaryShift P lo hi hl hh
  zero x:=(kn_actual_ingoing_glued_stationary_all_real_group P lo hi hl hh 0 0 x).1
  add t s x:=by
    rw [add_comm t s]
    exact (kn_actual_ingoing_glued_stationary_all_real_group P lo hi hl hh t s x).2.symm

theorem kn_actual_canonical_same_electrovac_future_flow_and_DOC
    (P:Parameters) (Qe Qm δ:ℝ) (charge:P.charge=physicalTotalKNCharge Qe Qm)
    (δ0:0<δ) (δ1:δ≤1) (near:3*P.M/4≤outer P-δ)
    (B:∀r∈Ioo (outer P-δ) (outer P+δ),-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let lo:=outer P-δ
    let hi:=outer P+δ
    let hl : lo<outer P:=sub_lt_self _ δ0
    let hh : outer P<hi:=lt_add_of_pos_right _ δ0
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let D:=range (exteriorIncl e)
    let φ:=knActualCanonicalSingleIngressFlow P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=knActualCarrierCharts (knSignedOpenRadial lo hi)
    let _ : ChartedSpace E (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃(g F:MetricField (Space e)) (V T:(x:Space e)→TVec x) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),
      T2Space (Space e)∧SecondCountableTopology (Space e)∧IsManifold STModel ∞ (Space e)∧
      SmoothTwoTensor g∧SmoothTwoTensor F∧IsAlternating F∧LorentzSignature g∧PhysicalEquations g F∧
      ContinuousDirection V∧(∀x,g x (V x) (V x)<0)∧
      ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>φ.eval z.1 z.2)∧Generates φ T∧
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)∧
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)∧
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLMetric P x u v)∧
      (∀x u v,F (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLFaraday P Qe Qm x u v)∧
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=
        knActualNativeSignedMetric P (knSignedOpenRadial lo hi) (knOriginalOnlyIngoingSign i) x u v)∧
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=
        knActualNativeOpenFaraday P (knSignedOpenRadial lo hi) Qe Qm x u v)∧
      (∀x u,FutureCausal g V (exteriorIncl e x) (Jx x u)↔
        FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) x u)∧
      (∀p q:D,CausalReach g V p.val q.val→CausalIn g V D p q)∧
      (∀R (A:Set (Space e)),A⊆D→exteriorIncl e '' {y:X|R<y.2.1.val}⊆saturation φ A→
        chronoPast g V (saturation φ A)=D∧DOC g V φ A=D) := by
  intro lo hi hl hh X K e D φ
  let U:=knSignedOpenRadial lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : IsManifold I ∞ (Space e):=kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let m : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  have l0 : 0≤lo:=by exact (by linarith only [P.mass_pos] : 0≤3*P.M/4).trans near
  have δp : δ<outer P:=by linarith only [near,P.mass_pos]
  have h1 : hi≤outer P+1:=by dsimp only [hi];linarith only [δ1]
  have ρ0 : 0<δ/3:=div_pos δ0 (by norm_num)
  have c : outer P+2*(δ/3)≤hi:=by dsimp only [hi];linarith only [δ0]
  obtain ⟨t2,sc⟩:=kn_original_same_ingoing_only_gluing_is_Hausdorff_second_countable P lo hi hl hh
  obtain ⟨g,F,Jx,Jc,gS,FS,FA,L,Eq,Dx,Dc,GX,FX,GC,FC⟩:=
    kn_actual_glued_only_ingoing_KN_and_whole_BL_is_one_physical_electrovac P Qe Qm δ charge δ0 δp B
  obtain ⟨V,W,VC,V0,VR,VX,VW⟩:=kn_actual_only_ingoing_original_glue_has_one_future_direction
    P lo hi (δ/3) ρ0 l0 hl hh c B g Jx Jc Dx Dc GX GC
  obtain ⟨NR,R⟩:=kn_actual_original_ingoing_ambient_causal_cannot_return P lo hi l0 near h1 hl hh B
    g V Jc W Dc GC VR VW
  have S : ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>φ.eval z.1 z.2):=
    kn_actual_complete_ingoing_glued_stationary_action_is_smooth P lo hi hl hh
  let T:=fun x:Space e=>velocity (fun t=>φ.eval t x) 0
  have TG : Generates φ T:=actual_original_joint_smooth_flow_generates_its_same_initial_velocity φ S
  refine ⟨g,F,V,T,Jx,Jc,t2,sc,m,gS,FS,FA,L,Eq,VC,V0,S,TG,Dx,Dc,GX,FX,GC,FC,VX,R,?_⟩
  intro R₀
  exact kn_actual_original_same_ambient_DOC_from_original_cofinal_communication P lo hi hl hh R₀
    g V Jx φ (fun _ _=>rfl) Dx GX VX NR

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualCanonicalSingleIngressFlow
#print axioms EMClassification.KNConverse.kn_actual_canonical_same_electrovac_future_flow_and_DOC
