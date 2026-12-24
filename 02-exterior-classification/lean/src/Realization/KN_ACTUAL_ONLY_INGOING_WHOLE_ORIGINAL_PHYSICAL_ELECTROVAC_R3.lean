import TOD2_REALIZATION_KN_ACTUAL_NATIVE_FULL_BL_ORIGINAL_ELECTROVAC_R8
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_ALL_POLES_PHYSICAL_ELECTROVAC_R10
import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_WHOLE_PHYSICAL_FIELDS_R2
import TOD2_REALIZATION_ACTUAL_GLUE_SAME_PREFERRED_CHART_PHYSICAL_EQUATIONS
import TOD2_REALIZATION_ACTUAL_GLUE_SAME_NATIVE_LORENTZ_SIGNATURE_R2

/-! One real smooth Lorentz electrovac metric and Faraday tensor
on the original glued KN representative. The equations hold in
the actual preferred atlas everywhere, including both ordinary
native poles and on both signs of each attached outer root. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
local notation "E" => SpaceTimeModel

theorem kn_actual_glued_only_ingoing_KN_and_whole_BL_is_one_physical_electrovac
    (P:Parameters) (Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (ρ0:0<ρ) (ρp:ρ<outer P)
    (B:∀r∈Ioo (outer P-ρ) (outer P+ρ),-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let lo:=outer P-ρ
    let hi:=outer P+ρ
    let hl : lo<outer P:=sub_lt_self _ ρ0
    let hh : outer P<hi:=lt_add_of_pos_right _ ρ0
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      knActualCarrierCharts (knSignedOpenRadial lo hi)
    let _ : ChartedSpace E (KNTrueOpenProduct (knSignedOpenRadial lo hi)):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃(g F:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),
      SmoothTwoTensor g∧SmoothTwoTensor F∧IsAlternating F∧LorentzSignature g∧PhysicalEquations g F∧
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)∧
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)∧
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLMetric P x u v)∧
      (∀x u v,F (exteriorIncl e x) (Jx x u) (Jx x v)=knActualNativeBLFaraday P Qe Qm x u v)∧
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=
        knActualNativeSignedMetric P (knSignedOpenRadial lo hi) (knOriginalOnlyIngoingSign i) x u v)∧
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=
        knActualNativeOpenFaraday P (knSignedOpenRadial lo hi) Qe Qm x u v) := by
  intro lo hi hl hh X K e
  let U:=knSignedOpenRadial lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : ∀_:Unit,IsManifold I ∞ (KNSignedCollarCarrier lo hi):=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀_:Unit,ChartedSpace E (KNSignedCollarCarrier lo hi):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∃(g F:MetricField (Space e)) (Jx:X→E≃L[ℝ]E) (Jc:Unit→K→E≃L[ℝ]E),_
  obtain ⟨g,F,Jx,Jc,Dx,Dc,gS,FS,A,gX,FX,gC,FC⟩:=
    kn_actual_only_ingoing_KN_carries_same_smooth_native_metric_and_Faraday
      P lo hi Qe Qm (sub_pos.mpr ρp).le hl hh
  let exg:=knActualNativeBLMetric P
  let exF:=knActualNativeBLFaraday P Qe Qm
  let cg:=fun i:Unit=>knActualNativeSignedMetric P U (knOriginalOnlyIngoingSign i)
  let cF:=fun _:Unit=>knActualNativeOpenFaraday P U Qe Qm
  have es (i:Unit) : (knOriginalOnlyIngoingSign i)^2=1 := by norm_num [knOriginalOnlyIngoingSign]
  have LX : LorentzSignature exg:=(kn_actual_original_native_BL_exterior_is_globally_hyperbolic P).2.1
  have LC (i:Unit):LorentzSignature (cg i):=
    (kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone P lo hi (knOriginalOnlyIngoingSign i)
      (es i) (sub_pos.mpr ρp).le B).2.1
  have L := original_glued_lorentz_signature_from_same_physical_tangent_equivalences
    e exg cg g Jx Jc gX gC LX LC
  have QX : PhysicalEquations exg exF:=kn_actual_native_full_BL_whole_original_electrovac P Qe Qm C
  have QC (i:Unit) : PhysicalEquations (cg i) (cF i):=
    kn_actual_native_whole_signed_physical_fields_solve_at_both_poles_and_through_root
      P (knOriginalOnlyIngoingSign i) Qe Qm ρ C (es i) ρ0 ρp B
  have Q := original_glued_two_physical_fields_solve_from_same_native_equations
    knProductToPublishedModel e (kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh)
      exg exF cg cF g F Jx Jc Dx Dc gX FX gC FC QX QC
  exact ⟨g,F,Jx,Jc,gS,FS,A,L,Q,Dx,Dc,gX,FX,gC,FC⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_glued_only_ingoing_KN_and_whole_BL_is_one_physical_electrovac
