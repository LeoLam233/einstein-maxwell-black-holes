import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRESCRIBED_PRIMITIVE_IS_MINUS_D_TIMES_THE_COVARIANT_SHIFT_ON_THE_TRUE_ROTATING_SECTION_WITH_NO_METRIC_CONNECTION_OR_FORM_INPUT_M39
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40

/-! The mixed terms of w are not simply declared stationary.
They are obtained from the same old metric and the Ernst norm; the
transformed metric has zero original time derivative in every slot. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel

theorem kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    (∀i j,translationInvariantOn (eAxis 0) (fun z=>G z i j) Ω) ∧
      ∀z∈Ω,∀i j,chartPartial (fun a=>G a i j) z 0=0 := by
  intro U D w G
  have us:translationInvariantOn (eAxis 0) U Ω:=by
    intro r x hx hy
    change (1-Er (x+r • eAxis 0))/2=(1-Er x)/2
    rw [P.ernst.ernstStationary r x hx hy]
  have ds:translationInvariantOn (eAxis 0) D Ω:=by
    intro r x hx hy
    change Complex.normSq (chiAngle (U (x+r • eAxis 0)) (Real.pi/2))=Complex.normSq (chiAngle (U x) (Real.pi/2))
    rw [us r x hx hy]
  have ws (i:Ix4):translationInvariantOn (eAxis 0) (fun z=>w z i) Ω:=by
    intro r x hx hy
    have gg:g (x+r • eAxis 0)=g x:=Matrix.ext (fun a b=>P.gStationary a b r x hx hy)
    change actualRecoveryNativeGaugeFromOldMetric g D (x+r • eAxis 0) i=actualRecoveryNativeGaugeFromOldMetric g D x i
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [ds r x hx hy,gg]
  have st:= (actual_registered_metric_stationary g U (fun _=>w) Ω (Real.pi/2) P.gStationary us ws).2
  obtain ⟨gs,_,_⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  exact ⟨st,fun z hz i j=>actual_translationInvariant_direction_zero (eAxis 0) (fun a=>G a i j) Ω P.ernst.isOpen (st i j) ((gs i j).differentiableOn (by simp)) z hz⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart
