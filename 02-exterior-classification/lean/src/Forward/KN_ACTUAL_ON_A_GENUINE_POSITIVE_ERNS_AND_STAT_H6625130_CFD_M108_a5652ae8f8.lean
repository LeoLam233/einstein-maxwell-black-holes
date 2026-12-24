import TOD2_FORWARD_KN_ACTUAL_EVERY_SPATIAL_SLOT_OF_BOTH_TRUE_GLOBAL_CHARGE_AND_CURVATURE_FORMS_IN_THE_ORIGINAL_POSITIVE_HORIZONTAL_STATIONARY_ROOM_I_H607331B58D_M106
import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_OLD_ERNST_CHART_ITSELF_PROJECTS_EVERY_EVENT_ONTO_THE_ZERO_TIME_SECTION_AND_ITS_ACTUAL_TRANSFORMED_METRIC_PHY_H23FDBCC28E_M104
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_genuine_native_Ernst_room_with_its_original_positive_time_gap_pays_all_smooth_spatial_curvature_paired_electric_and_physical_stationary_covector_rows_including_ergoregion_points_before_any_spin_vanishes
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let Z:=registeredAngleSecond U K (fun _=>w) t
    let β:=fun z:E=>(writtenAngleQSecond (U z) t).im
    (∀i j,ContDiffOn ℝ ∞ (fun z=>C z i j) Ω) ∧
    (∀i j:Ix3,ContDiffOn ℝ ∞ (fun z=>(Z z i.succ j.succ).im-(β z/2)*C z i j) Ω) ∧
    ∀i:Ix3,ContDiffOn ℝ ∞ (fun z=>G z 0 i.succ) Ω:=by
  intro U t D w G C Z β
  let o:=P.ernst.isOpen
  have gs:=(actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe).1
  have us:ContDiffOn ℝ ∞ U Ω:=actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth
  have ws:∀j,ContDiffOn ℝ ∞ (fun y=>w y j) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P (fun z hz=>(safe z hz).ne')).1
  have un(z:E) (hz:z∈Ω):U z≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P z hz (safe z hz)
  have deq:D=fun z=>Complex.normSq (U z):=by
    funext z
    change Complex.normSq (chiAngle (U z) (Real.pi/2))=_
    rw [kn_sZero_actual_angle_uses_U]
  have ds:ContDiffOn ℝ ∞ D Ω:=by
    rw [deq];simp only [Complex.normSq_apply]
    have re:=Complex.reCLM.contDiff.comp_contDiffOn us
    have im:=Complex.imCLM.contDiff.comp_contDiffOn us
    exact (re.mul re).add (im.mul im)
  have dn(z:E) (hz:z∈Ω):D z≠0:=by rw [deq]; exact (Complex.normSq_pos.mpr (un z hz)).ne'
  let J:=fun z:E=>actualRankA stationTime (w z) (D z)
  have js(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>J z i j) Ω:=by
    change ContDiffOn ℝ ∞ (fun z=>(1:FourMatrix) i j+rankTerm stationTime (fun k=>w z k/D z) i j) Ω
    simp_rw [rankTerm_slot]
    exact contDiffOn_const.add (contDiffOn_const.mul ((ws j).div ds dn))
  have zz(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>Z z i j) Ω:=by
    have con:=Complex.conjCLE.contDiff.comp_contDiffOn us
    have tw:ContDiffOn ℝ ∞ (fun z=>(2:ℂ)*U z) Ω:=contDiffOn_const.mul us
    have inv₂:ContDiffOn ℝ ∞ (fun z=>((2:ℂ)*U z)⁻¹) Ω:=fun z hz=>(actual_real_smooth_complex_inverse (fun y=>(2:ℂ)*U y) z ∞ (tw.contDiffAt (o.mem_nhds hz)) (mul_ne_zero (by norm_num) (un z hz))).contDiffWithinAt
    have coeff:ContDiffOn ℝ ∞ (fun z=> -(star (U z)/(2*U z))) Ω:=by
      apply ((con.mul inv₂).neg).congr
      intro z _
      simp [Function.comp_apply,div_eq_mul_inv]
    have read(a b:Ix4):ContDiffOn ℝ ∞ (fun z=>(J z a i:ℂ)*(J z b j:ℂ)*K z a b) Ω:=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (js a i)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (js b j))).mul (P.ernst.Hsmooth a b)
    have smooth:ContDiffOn ℝ ∞ (fun z=> -(star (U z)/(2*U z))*(∑a:Ix4,∑b:Ix4,(J z a i:ℂ)*(J z b j:ℂ)*K z a b)) Ω:=
      coeff.mul (ContDiffOn.sum (fun a _=>ContDiffOn.sum (fun b _=>read a b)))
    apply smooth.congr
    intro z hz
    exact congrFun (congrFun (kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient U K (fun _=>w) z (un z hz)) i) j
  have cc(i j:Ix3):ContDiffOn ℝ ∞ (fun z=>C z i j) Ω:=by
    intro z hz
    have jet(a b:Ix4):ContDiffAt ℝ ∞ (fun y=>chartPartial (fun v=>w v a) y b) z:=(((ws a).contDiffAt (o.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have base:=actual_registered_theta_smooth U K 0 z ∞ ((us z hz).contDiffAt (o.mem_nhds hz)) (fun a b=>(P.ernst.Hsmooth a b z hz).contDiffAt (o.mem_nhds hz)) i.succ j.succ
    have theta:=Complex.reCLM.contDiff.contDiffAt.comp z base.1
    exact (((jet j.succ i.succ).sub (jet i.succ j.succ)).sub theta).contDiffWithinAt
  have bet:ContDiffOn ℝ ∞ β Ω:=by
    have iv:ContDiffOn ℝ ∞ (fun z=>(U z)⁻¹) Ω:=fun z hz=>(actual_real_smooth_complex_inverse U z ∞ (us.contDiffAt (o.mem_nhds hz)) (un z hz)).contDiffWithinAt
    have v:ContDiffOn ℝ ∞ (fun z=>1-(1+cosAngle t)/U z) Ω:=by
      simp only [div_eq_mul_inv]
      exact contDiffOn_const.sub (contDiffOn_const.mul iv)
    have h:=Complex.imCLM.contDiff.comp_contDiffOn v
    apply h.congr
    intro z _
    change (writtenAngleQSecond (U z) t).im=(1-(1+cosAngle t)/U z).im
    rw [writtenAngleQSecond,show chiAngle (U z) t=U z from kn_sZero_actual_angle_uses_U _]
  refine ⟨cc,fun i j=>?_,fun i=>gs 0 i.succ⟩
  exact (Complex.imCLM.contDiff.comp_contDiffOn (zz i.succ j.succ)).sub ((bet.div_const 2).mul (cc i j))
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_native_Ernst_room_with_its_original_positive_time_gap_pays_all_smooth_spatial_curvature_paired_electric_and_physical_stationary_covector_rows_including_ergoregion_points_before_any_spin_vanishes
