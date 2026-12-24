import TOD2_FORWARD_KN_ACTUAL_THE_TWO_FULL_NATIVE_ROTATED_FIELDS_SATISFY_THE_ORIGINAL_PHYSICAL_FARADAY_LINEAR_COMBINATION_ON_EVERY_FOUR_TANGENT_COLUMNS_WITHOUT_ZERO_SPIN_OR_NONZERO_CHARGE_M92
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import integration_tod3.RecoveryActualZeroHorizontalCurvatureDeterminesTheFullNativeCanonicalPrimitiveCurlFromTheOriginalErnstFields
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryTransform StationaryRicci StationaryPrimitive StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_second_horizontal_complex_electromagnetic_field_in_the_true_prescribed_native_gauge_is_smooth_at_every_regular_point_even_before_the_curvature_is_forced_to_vanish
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀y∈Ω,0<1+g y 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    ∀i j,ContDiffOn ℝ ∞ (fun z=>registeredAngleSecond U B W t z i j) Ω:=by
  intro U t D w W i j z hz
  have un(y:E) (hy:y∈Ω):U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P y hy (safe y hy)
  have us:ContDiffAt ℝ ∞ U z:=((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)
  have ds:ContDiffAt ℝ ∞ D z:=by
    have eq:D=fun y=>Complex.normSq (registeredPrimitiveChi U 0 y):=actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale U
    rw [eq]
    exact (actual_registered_theta_smooth U B 0 z ∞ us (fun a b=>(P.ernst.Hsmooth a b z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)) 0 0).2
  have dn:D z≠0:=by change Complex.normSq (chiAngle (U z) t)≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr (un z hz)).ne'
  have ws(i:Ix4):ContDiffAt ℝ ∞ (fun y=>w y i) z:=((actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F B P (fun y hy=>(safe y hy).ne')).1 i z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)
  let A:=fun y=>actualRankA stationTime (w y) (D y)
  let a:=fun y=> -(star (U y)/(2*U y))
  have uc:ContDiffAt ℝ ∞ (fun y=>star (U y)) z:=Complex.conjCLE.contDiff.contDiffAt.comp z us
  have const:ContDiffAt ℝ ∞ (fun _:E=>(2:ℂ)) z:=contDiffAt_const
  have um:ContDiffAt ℝ ∞ (fun y=>(2:ℂ)*U y) z:=const.mul us
  have im:ContDiffAt ℝ ∞ (fun y=>((2:ℂ)*U y)⁻¹) z:=um.inv (mul_ne_zero (by norm_num : (2:ℂ)≠0) (un z hz))
  have aq:ContDiffAt ℝ ∞ (fun y=>star (U y)/((2:ℂ)*U y)) z:=by simpa only [div_eq_mul_inv] using uc.mul im
  have aa:ContDiffAt ℝ ∞ a z:=aq.neg
  have ac(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>(A y k l:ℂ)) z:=by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp z
    change ContDiffAt ℝ ∞ (fun y=>(1:FourMatrix) k l+rankTerm stationTime (fun i=>w y i/D y) k l) z
    simp only [rankTerm_slot]
    exact contDiffAt_const.add (contDiffAt_const.mul ((ws l).div ds dn))
  have bs(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>B y k l) z:=(P.ernst.Hsmooth k l z hz).contDiffAt (P.ernst.isOpen.mem_nhds hz)
  have sum:ContDiffAt ℝ ∞ (fun y=>a y*(∑k:Ix4,∑l:Ix4,(A y k i:ℂ)*(A y l j:ℂ)*B y k l)) z:=
    aa.mul (ContDiffAt.sum (fun k _=>ContDiffAt.sum (fun l _=>((ac k i).mul (ac l j)).mul (bs k l))))
  have here:∀ᶠ y in 𝓝 z,y∈Ω:=P.ernst.isOpen.mem_nhds hz
  apply ContDiffAt.contDiffWithinAt
  apply sum.congr_of_eventuallyEq
  filter_upwards [here] with y hy
  exact congrFun (congrFun (kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient U B W y (un y hy)) i) j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_second_horizontal_complex_electromagnetic_field_in_the_true_prescribed_native_gauge_is_smooth_at_every_regular_point_even_before_the_curvature_is_forced_to_vanish
