import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_HORIZONTAL_SLICE_OWNS_AT_EVERY_EVENT_A_REAL_SMOOTH_LOCAL_TWO_FIELD_ELECTROVAC_GAUGE_WITH_THE_SAME_METRIC_AND_BOTH_FULL_FIELDS_AND_ALL_FOUR_POTENTIAL_ROWS_M92
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_SECOND_FIELD_AND_ITS_COMPANION_ALREADY_FORM_THE_SAME_NATIVE_HODGE_PAIR_OF_THE_FULL_PROJECTIVE_METRIC_ON_EV_HF01D52DE6C_M91
import integration_tod3.StationaryActualRotationPointGeometry
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open KNConverse

theorem kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H) (x:E) (hx:x∈Ω) (un:originalU Er x≠0):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U w t
    let A:=registeredAngleFirst U Φ F H w t
    let B:=registeredAngleSecond U H w t
    (G x).det<0 ∧ skew (A x) ∧ skew (B x) ∧ IsWrittenSelfDual G A x ∧ IsWrittenSelfDual G B x:=by
  intro U t w G A B
  obtain ⟨V,_,_,_,gm,ra,rb⟩:=kn_actual_the_true_horizontal_gauge_at_each_one_event_is_realized_by_a_genuine_open_room_two_field_Einstein_Maxwell_solution_with_the_same_metric_and_both_fields_at_that_event_and_its_own_true_curvature Ω g Er Φ F H P x hx
  have ch:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un
  let Gv:=registeredAngleMetric g U V.angle t
  let Av:=registeredAngleFirst U Φ F H V.angle t
  let Bv:=registeredAngleSecond U H V.angle t
  have Gx:Gv x=G x:=gm
  have neg:=(actual_canonical_rotation_frame Ω g Er Φ F H P V t x hx ch).1
  have m:=actual_canonical_Maxwell_read_at Ω g Er Φ F H P V t x hx ch
  have alt:=actual_registered_angle_alternating U Φ F H w t x (P.Fskew x hx) (P.ernst.Hskew x hx)
  have transfer (R T:E→Two) (id:R x=T x) (old:IsWrittenSelfDual Gv R x):IsWrittenSelfDual G T x:=by
    have r:readRealTwo R x=readRealTwo T x:=congrArg complexReMatrix id
    have b:readImagTwo R x=readImagTwo T x:=congrArg complexImMatrix id
    exact ⟨(kn_actual_the_four_dimensional_written_Hodge_depends_only_on_the_metric_and_two_form_at_one_event G Gv _ _ x Gx.symm r.symm).trans (old.1.trans b),
      (kn_actual_the_four_dimensional_written_Hodge_depends_only_on_the_metric_and_two_form_at_one_event G Gv _ _ x Gx.symm b.symm).trans (old.2.trans (congrArg Neg.neg r))⟩
  refine ⟨?_,alt.1,alt.2,transfer Av A ra m.1.2.2.1,transfer Bv B rb m.2.2.2.1⟩
  change (Gv x).det<0 at neg
  rw [←Gx];exact neg

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart
