import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_INVERSE_ADM_AND_TRUE_STATIONARY_RANK_PULL_PRESERVE_ALL_BASIC_COVECTORS_AND_GIVE_THE_EXACT_RADIAL_TIMELIKE_SQUARE_M75
import TOD2_FORWARD_KN_ACTUAL_THE_OLD_KILLING_NORM_AND_BOTH_GENUINE_ERNST_SCALARS_PAY_THE_TRUE_SHIFT_LENGTH_AND_THE_ORIGINAL_ROTATION_CONSTANT_M51
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_same_genuine_old_metric_raises_each_measured_basic_radial_cotangent_to_D_times_its_ADM_energy_minus_its_axial_square_before_picking_any_horizon
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω) (e:Tangent):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    let h:=restMassPhysicalSpatialBlock G y
    let X:=(actualRecoveryTrueProductShift G y).ofLp
    let N:=restMassTrueGraphLapse G y
    let a:=knActualBasicRadialCovector (N • e)
    let k:=∑i:Ix3,e i*X i
    let W:=∑i:Ix3,∑j:Ix3,h⁻¹ i j*(e i*e j)
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
      0<D y ∧ frameTwoEval (g y)⁻¹ a a=D y*(N^2*W-k^2):=by
  intro U D w G h X N a k W pos
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy (safe y hy)
  have den:D y=Complex.normSq (U y):=by change Complex.normSq (chiAngle (U y) (Real.pi/2))=_;rw [kn_sZero_actual_angle_uses_U]
  have dp:0<D y:=den ▸ Complex.normSq_pos.mpr un
  have time:(∑j:Ix4,stationTime j*w y j)=1-D y:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe y hy pos
  have hd:0<h.det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1
  have np:0<N:=(rest_mass_true_graph_normal_really_future_and_unit G y conn lor hd).1
  let J:=actualRankA stationTime (w y) (D y)
  have uj:IsUnit J.det:=isUnit_iff_ne_zero.mpr (by rw [actual_rank_det _ _ _ dp.ne' time];exact one_div_ne_zero dp.ne')
  have ug:IsUnit (g y).det:=isUnit_iff_ne_zero.mpr (P.gNeg y hy).ne
  have us:IsUnit (D y • g y).det:=by rw [Matrix.det_smul];exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ dp.ne')).mul ug
  have rank:G y=J.transpose*(D y • g y)*J:=by
    change D y • (J.transpose*g y*J)=_
    rw [Matrix.mul_smul,Matrix.smul_mul]
  have ar:J.transpose *ᵥ a=a:=kn_actual_the_section_coordinate_covector_with_zero_time_slot_is_unchanged_in_the_genuine_original_stationary_rank_pull _ _ _
  have inv:=kn_actual_the_true_dual_vector_square_of_a_four_covector_respects_a_genuine_nondegenerate_pullback (D y • g y) (G y) J us uj rank a
  rw [ar] at inv
  let u:=Units.mk0 (D y) dp.ne'
  have invs:=Matrix.inv_smul' (A:=g y) u ug
  change (D y • g y)⁻¹=(D y)⁻¹ • (g y)⁻¹ at invs
  have sc(r:ℝ) (B:FourMatrix):frameTwoEval (r • B) a a=r*frameTwoEval B a a:=by
    simp only [frameTwoEval_read,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [invs,sc] at inv
  have shear:=kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G y conn lor sy pos
  have b:=kn_actual_the_measured_ADM_shear_and_the_true_spatial_inverse_compute_the_basic_radial_cotangent_square_with_its_own_unchanged_axial_read h N np (isUnit_iff_ne_zero.mpr hd.ne') X e
  change frameTwoEval ((knActualUnitDetADMShear X).transpose * actualRecoveryStaticBlock (N^2) h * knActualUnitDetADMShear X)⁻¹ a a=N^2*W-k^2 at b
  rw [←shear] at b
  refine ⟨dp,?_⟩
  calc
    _=D y*((D y)⁻¹*frameTwoEval (g y)⁻¹ a a):=by rw [←mul_assoc,mul_inv_cancel₀ dp.ne',one_mul]
    _=D y*(N^2*W-k^2):=congrArg (fun r:ℝ=>D y*r) (inv.symm.trans b)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_genuine_old_metric_raises_each_measured_basic_radial_cotangent_to_D_times_its_ADM_energy_minus_its_axial_square_before_picking_any_horizon
