import TOD2_FORWARD_KN_ACTUAL_A_GIVEN_MATCHED_ELECTROVAC_PRIMITIVE_USED_BY_THE_NONLINEAR_NORMAL_ROOM_PRODUCES_THE_GENUINE_CORRECTED_HORIZONTAL_SHAPE__H2A7FFBC58B_M104
import TOD2_FORWARD_KN_ACTUAL_EVERY_SPECIFIED_REGULAR_ELECTROVAC_PRIMITIVE_HAS_THE_SAME_ORIGINAL_PHYSICAL_STATIONARY_HORIZONTAL_FRAME_GRAM_CURL_AND_TRUE_TIME_ROW_THROUGHOUT_THE_FULL_ERNST_ROOM_M105
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryTransform StationaryRicci StationaryRotation
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

theorem kn_actual_every_true_electrovac_primitive_that_agrees_at_the_marked_event_of_the_same_genuine_horizontal_graph_produces_its_corrected_shape_in_every_actual_spin_tetrad_without_any_assumed_jet_registration
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀z∈Ω,0<1+g z 0 0) (V:CanonicalRotationPrimitive Ω (originalU Er) B) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let ν:=restMassTrueGraphNormal G x
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let A:=registeredAngleMetric g U V.angle t
    let e:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
    let H:=fun i j:Ix3=>chartB A x (normChartNabla A (e j.succ) x (e i.succ x)) ν
    let S:SpinRealMatrix:=fun i j=> -(H i j+H j i)/2
    (∀u:Tangent,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) u) → V.angle t x=w x →
    ∀J:FourMatrix,ηLorentzFour=J.transpose*G x*J → 0<J.det → (∀i:Ix3,J 0 i.succ=0) →
      let L:=actualRecoveryNativeSpatialFrameBlock J
      L.transpose*S*L=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J x:=by
  intro U t w G ν C A e H S pos matchAt
  have all:=kn_actual_every_specified_original_electrovac_primitive_not_just_a_separately_chosen_one_has_the_full_stationary_physical_horizontal_frame_metric_and_curl_on_the_same_Ernst_room Ω g Er Φ F B P safe V
  obtain ⟨_,reg,_,_,br,no,sk⟩:=all x hx
  apply kn_actual_the_given_point_matched_electrovac_primitive_of_the_genuine_normal_spatial_room_has_the_actual_original_corrected_shape_in_the_identical_physical_spin_frame Ω g Er Φ F B P safe V x hx pos matchAt (fun i=>(reg i).differentiableAt (by simp)) _ br no sk
  intro i j
  filter_upwards [P.ernst.isOpen.mem_nhds hx] with z hz
  exact (all z hz).2.2.1 i j
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_true_electrovac_primitive_that_agrees_at_the_marked_event_of_the_same_genuine_horizontal_graph_produces_its_corrected_shape_in_every_actual_spin_tetrad_without_any_assumed_jet_registration
