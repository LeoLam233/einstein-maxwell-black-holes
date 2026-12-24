import TOD2_FORWARD_KN_ACTUAL_ONE_CLOSED_BASIC_CONSTANT_CORRECTION_PRODUCES_A_GENUINE_ELECTROVAC_LOCAL_PRIMITIVE_EQUAL_TO_THE_PRESCRIBED_HORIZONTAL_C_HA66E4AC490_M92
import integration_tod3.StationaryActualLocalPhysicalOutput
namespace EMClassification.Tod3.Recovery
open Set Filter StationaryRicci StationaryTransform StationaryRotation KNConverse ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_the_true_horizontal_gauge_at_each_one_event_is_realized_by_a_genuine_open_room_two_field_Einstein_Maxwell_solution_with_the_same_metric_and_both_fields_at_that_event_and_its_own_true_curvature
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F K:SpaceTimeModel→Two)
    (room:ActualOriginalRotationChart Ω g Er Φ F K) (y:SpaceTimeModel) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let δ:=registeredAngleD U t
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g δ
    ∃V:CanonicalRotationPrimitive Ω U K,V.angle t y=w t y ∧
      (∀z∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (V.angle t v)) z)=registeredPrimitiveTheta U K 0 z) ∧
      (∀z∈Ω,U z≠0→ActualRotationAt g Er Φ F K V.angle t z) ∧
      registeredAngleMetric g U V.angle t y=registeredAngleMetric g U w t y ∧
      registeredAngleFirst U Φ F K V.angle t y=registeredAngleFirst U Φ F K w t y ∧
      registeredAngleSecond U K V.angle t y=registeredAngleSecond U K w t y:=by
  intro U t δ w
  obtain ⟨V,matchVal,curl⟩:=kn_actual_the_horizontal_covector_of_the_given_raw_metric_and_normalized_clock_at_any_event_is_the_value_of_a_true_smooth_EM_primitive_with_all_real_spatial_curl_rows Ω g Er K room.ernst y hy
  have data:V.angle t y=w t y:=matchVal
  refine ⟨V,data,curl,?_,?_,?_,?_⟩
  · intro z hz un
    exact actual_canonical_rotation_on_written_chart Ω g Er Φ F K room V t z hz ((kn_sZero_actual_angle_uses_U _).symm ▸ un)
  · change actualRankMetric (g y) stationTime (V.angle t y) (δ y)=actualRankMetric (g y) stationTime (w t y) (δ y)
    rw [data]
  · unfold registeredAngleFirst rankScaledField rankUnscaledField
    rw [data]
  · unfold registeredAngleSecond rankScaledField rankUnscaledField
    rw [data]

theorem kn_actual_the_prescribed_horizontal_fields_on_the_actual_same_section_immediately_have_both_correct_complex_potential_contractions_in_all_four_original_columns_without_any_assumption_of_zero_twist_or_spin
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F K:SpaceTimeModel→Two)
    (room:ActualOriginalRotationChart Ω g Er Φ F K) (y:SpaceTimeModel) (hy:y∈Ω) (un:originalU Er y≠0):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let A:=registeredAngleFirst U Φ F K w t
    let B:=registeredAngleSecond U K w t
    iTwo (realToComplexSlot stationTime) (A y)=chartPotentialOne (fun z=>Φ z/U z) y ∧
    iTwo (realToComplexSlot stationTime) (B y)=chartPotentialOne (fun z=>manuscriptV₂ Er (sinAngle t) z/U z) y:=by
  intro U t w A B
  obtain ⟨V,_,_,solve,_,ra,rb⟩:=kn_actual_the_true_horizontal_gauge_at_each_one_event_is_realized_by_a_genuine_open_room_two_field_Einstein_Maxwell_solution_with_the_same_metric_and_both_fields_at_that_event_and_its_own_true_curvature Ω g Er Φ F K room y hy
  have r:=(solve y hy un).2
  change iTwo (realToComplexSlot stationTime) (registeredAngleFirst U Φ F K V.angle t y)=_ ∧
    iTwo (realToComplexSlot stationTime) (registeredAngleSecond U K V.angle t y)=_ at r
  rw [ra,rb] at r
  simpa only [kn_sZero_actual_angle_uses_U] using r

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_horizontal_gauge_at_each_one_event_is_realized_by_a_genuine_open_room_two_field_Einstein_Maxwell_solution_with_the_same_metric_and_both_fields_at_that_event_and_its_own_true_curvature
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_prescribed_horizontal_fields_on_the_actual_same_section_immediately_have_both_correct_complex_potential_contractions_in_all_four_original_columns_without_any_assumption_of_zero_twist_or_spin
