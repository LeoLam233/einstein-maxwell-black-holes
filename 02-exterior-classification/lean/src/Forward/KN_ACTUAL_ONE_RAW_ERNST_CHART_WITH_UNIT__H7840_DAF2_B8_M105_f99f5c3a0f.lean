import TOD2_FORWARD_KN_ACTUAL_ONE_OLD_ERNST_SOURCE_ROOM_PRODUCES_A_SINGLE_GENUINE_WORKING_PRIMITIVE_WHOSE_HORIZONTAL_FRAME_IS_SMOOTH_EVERYWHERE_AND_R_H212E131811_M103
import TOD2_FORWARD_KN_ACTUAL_THE_NONINTEGRABLE_HORIZONTAL_FRAME_HAS_ITS_OWN_EVERYWHERE_SMOOTH_TIMELIKE_UNIT_NORMAL_COMPUTED_FROM_THE_PHYSICAL_GRAPH_GRAM_AND_THE_SAME_ELECTROVAC_MOVING_BASIS_M97
import TOD2_FORWARD_KN_ACTUAL_ONE_NATIVE_SPACELIKE_EVENT_IN_A_SMOOTH_STATIONARY_GAUGE_GIVES_ONE_OPEN_WINDOW_WHERE_THE_FULL_PHYSICAL_MOVING_NORMAL_IS__H3E705347DB_M105
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryTransform StationaryRotation SpinClifford ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_genuine_Ernst_chart_with_its_true_physical_spatial_Gram_at_the_original_event_pays_a_single_open_room_its_full_stationary_horizontal_frame_and_smooth_original_future_unit_normal_on_the_entire_room
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Q:=fun z:E=>fun i j:Ix4=>realExteriorChart w z i j-(registeredPrimitiveTheta U K 0 z i j).re
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) v) →
    ∃(V:CanonicalRotationPrimitive Ω U K) (R:Set E),IsOpen R ∧ x∈R ∧ R⊆Ω ∧
      let e:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
      let A:=registeredAngleMetric g U V.angle t
      let n:=fun z=>knActualMovingHorizontalVector e z (restMassTrueGraphNormal G z)
      V.angle t x=w x ∧ (∀i,ContDiffOn ℝ ∞ (e i) R) ∧ ContDiffOn ℝ ∞ n R ∧ ∀z∈R,
        (e 0 z=eAxis 0) ∧ (∀i j,chartB A z (e i z) (e j z)=G z i j) ∧
        (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (e i) z=0) ∧
        (∀i j,chartTrueFieldBracket (e i) (e j) z=Q z i j • eAxis 0) ∧
        0<restMassTrueGraphLapse G z ∧ chartB A z (n z) (n z)= -1 ∧
        chartB A z (n z) (eAxis 0)= -restMassTrueGraphLapse G z ∧
        ∀i:Ix3,chartB A z (n z) (e i.succ z)=0:=by
  intro U t D w G Q hp
  have c:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have gs(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) Ω:=c.1 i j
  have sy:(G x).transpose=G x:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t x
  have pos:0<(restMassPhysicalSpatialBlock G x).det:=
    (rest_mass_actual_spacelike_written_block_has_adapted_frame G x (c.2.2 x hx) (c.2.1 x hx) sy hp).1
  obtain ⟨V,atx,all⟩:=kn_actual_a_single_genuine_electrovac_primitive_owns_its_smooth_full_horizontal_stationary_frame_with_the_true_Gauss_metric_and_original_measured_vertical_bracket_on_the_entire_regular_source_not_just_at_the_normalization_event Ω g Er Φ F K P safe x hx
  let e:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
  let A:=registeredAngleMetric g U V.angle t
  have use(z:E) (hz:z∈Ω):e 0 z=eAxis 0 ∧ (∀i,ContDiffAt ℝ ∞ (e i) z) ∧
      (∀i j,chartB A z (e i z) (e j z)=G z i j) ∧
      (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (e i) z=0) ∧
      (∀i j,chartTrueFieldBracket (e i) (e j) z=Q z i j • eAxis 0):=by
    obtain ⟨ze,es,gr,com,br,_,_⟩:=all z hz
    exact ⟨ze,es,gr,com,br⟩
  obtain ⟨R,op,rx,sub,eld,nd,slots⟩:=
    kn_actual_a_single_spacelike_spatial_block_of_the_given_electrovac_moving_frame_produces_an_open_smooth_normal_and_positive_lapse_window_for_that_same_specified_primitive Ω P.ernst.isOpen G A e Q x hx gs c.2.2 c.2.1 pos use
  exact ⟨V,R,op,rx,sub,atx,eld,nd,slots⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_Ernst_chart_with_its_true_physical_spatial_Gram_at_the_original_event_pays_a_single_open_room_its_full_stationary_horizontal_frame_and_smooth_original_future_unit_normal_on_the_entire_room
