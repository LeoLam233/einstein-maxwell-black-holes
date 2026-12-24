import TOD2_FORWARD_KN_ACTUAL_EACH_ORIGINAL_ERNST_ROOM_MEASURES_ITS_NATIVE_AND_LOCAL_ELECTROVAC_KILLING_EXTERIORS_IN_THE_SAME_NORMAL_FRAME_WITH_THE_R_H38B48547AF_M102
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_ELECTROVAC_REPRESENTATIVE_ALREADY_PAYS_THE_TWO_FULL_ROTATED_MAXWELL_CONTRIBUTIONS_TO_THE_ORIGINAL_KILLING_EXTERIOR_IN_EACH_SPATIAL_NORMAL_ROW_BEFORE_RIGIDITY_M96
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_every_genuine_electrovac_primitive_matching_the_original_canonical_horizontal_gauge_at_a_single_event_has_its_mixed_Killing_exterior_rows_priced_by_the_actual_canonical_Maxwell_fields_in_the_same_oriented_normal_tetrad
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let A:=readRealTwo (registeredAngleFirst U Φ F H (fun _=>w) t)
    let B:=readRealTwo (registeredAngleSecond U H (fun _=>w) t)
    let q:=writtenAngleQFirst (U y) (Φ y) t
    let z:=writtenAngleQSecond (U y) t
    ∀(V:CanonicalRotationPrimitive Ω U H),V.angle t y=w y →
      ∀(J:FourMatrix),0<J.det → ηLorentzFour=J.transpose*G y*J →
      ∀i:Ix3,(J.transpose*writtenKillingTwo (registeredAngleMetric g U V.angle t) (fun _=>eAxis 0) y*J) i.succ 0/2=
        z.re*actualPairElectricWritten B y J i+z.im*actualPairMagneticWritten G B y J 1 i+
        q.re*actualPairElectricWritten A y J i+q.im*actualPairMagneticWritten G A y J 1 i:=by
  intro U t w G A B q z V vm J plus gram i
  let Gv:=registeredAngleMetric g U V.angle t
  let Av:=readRealTwo (registeredAngleFirst U Φ F H V.angle t)
  let Bv:=readRealTwo (registeredAngleSecond U H V.angle t)
  have vg:Gv y=G y:=by unfold Gv G registeredAngleMetric transformedPhysicalMetric;rw [vm]
  have va:Av y=A y:=by unfold Av A readRealTwo registeredAngleFirst rankScaledField rankUnscaledField;dsimp only;rw [vm]
  have vb:Bv y=B y:=by unfold Bv B readRealTwo registeredAngleSecond rankScaledField rankUnscaledField;dsimp only;rw [vm]
  have hv:ηLorentzFour=J.transpose*Gv y*J:=by rw [vg];exact gram
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy (safe y hy)
  have h:(J.transpose*writtenKillingTwo Gv (fun _=>eAxis 0) y*J) i.succ 0/2=
      z.re*actualPairElectricWritten Bv y J i+z.im*actualPairMagneticWritten Gv Bv y J 1 i+
      q.re*actualPairElectricWritten Av y J i+q.im*actualPairMagneticWritten Gv Av y J 1 i:=
    kn_actual_the_same_true_integrable_local_representative_on_the_original_Ernst_chart_gives_its_Shifted_Killing_exterior_on_all_three_mixed_normal_frame_directions_in_terms_of_both_original_complex_EM_fields Ω g Er Φ F H P V y hy un J plus hv i
  simpa only [actualPairElectricWritten,actualPairMagneticWritten,vg,va,vb] using h
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_genuine_electrovac_primitive_matching_the_original_canonical_horizontal_gauge_at_a_single_event_has_its_mixed_Killing_exterior_rows_priced_by_the_actual_canonical_Maxwell_fields_in_the_same_oriented_normal_tetrad
