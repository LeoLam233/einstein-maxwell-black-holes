import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_HORIZONTAL_SLICE_OWNS_AT_EVERY_EVENT_A_REAL_SMOOTH_LOCAL_TWO_FIELD_ELECTROVAC_GAUGE_WITH_THE_SAME_METRIC_AND_BOTH_FULL_FIELDS_AND_ALL_FOUR_POTENTIAL_ROWS_M92
import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci StationaryTransform StationaryPrimitive ChartCovariance KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀z∈Ω,0<1+g z 0 0) (W:CanonicalRotationPrimitive Ω (originalU Er) B):
    let G:=registeredAngleMetric g (originalU Er) W.angle (Real.pi/2)
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω) ∧ (∀z∈Ω,(G z).det<0) ∧ (∀z,(G z).transpose=G z) ∧ ∀z∈Ω,MetricConnectionAt G z:=by
  intro G
  let U:=originalU Er
  let t:=Real.pi/2
  let D:=registeredAngleD U t
  let r:=W.angle t
  have dd:D=(fun y=>Complex.normSq (registeredPrimitiveChi U 0 y)):=actual_recovery_the_registered_zero_angle_metric_scale_is_the_original_real_primitive_scale U
  have ds:ContDiffOn ℝ ∞ D Ω:=by
    rw [dd];intro y hy
    exact (actual_registered_theta_smooth U B 0 y ∞ (((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy))
      (fun a b=>(P.ernst.Hsmooth a b y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)) 0 0).2.contDiffWithinAt
  have dn(z:E) (hz:z∈Ω):D z≠0:=by
    change Complex.normSq (chiAngle (U z) (Real.pi/2))≠0
    rw [kn_sZero_actual_angle_uses_U]
    exact (Complex.normSq_pos.mpr (actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P z hz (safe z hz))).ne'
  have dsr(i:Ix4):ContDiffOn ℝ ∞ (fun z=>r z i) Ω:=by
    change ContDiffOn ℝ ∞ (fun z=>realThetaBlendZero (Real.cos t)*W.zero z i+realThetaBlendHalf (Real.cos t)*W.half z i) Ω
    exact (contDiffOn_const.mul (W.zeroSmooth i)).add (contDiffOn_const.mul (W.halfSmooth i))
  have sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω:=actual_recovery_smooth_native_stationary_rank_metric_is_obtained_from_the_individual_old_slots g r D Ω P.gSmooth dsr ds dn
  have det(z:E) (hz:z∈Ω):(G z).det<0:=by
    have v:r z 0=1-D z:=(actual_canonical_primitive_reads Ω U B P.ernst.isOpen W z hz).1 t
    have time:(∑i,stationTime i*r z i)=1-D z:=by simpa [stationTime,ite_mul] using v
    change (actualRankMetric (g z) stationTime (r z) (D z)).det<0
    rw [actual_rank_metric_det _ _ _ _ (dn z hz) time]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (dn z hz)) (P.gNeg z hz)
  have sy(z:E):(G z).transpose=G z:=actual_registered_metric_symmetry g U W.angle P.gSymm t z
  exact ⟨sm,det,sy,actual_genericChartMetricConnectionAt G Ω P.ernst.isOpen sm (fun z i j=>congrArg (fun A:FourMatrix=>A j i) (sy z)) (fun z hz=>(det z hz).ne)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point
