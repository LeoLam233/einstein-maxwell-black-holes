import integration_tod3.RecoveryActualSZeroStationaryInverse
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39
import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric

/-! Cancel the whole rank map from the Lorentzian scalar F₂:F₂,
including every potentially unbounded graph tilt. Only the original
regular g, H, one phase of modulus 1/2, and D⁻² remain. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryTransform StationaryRicci ChartCovariance PairedGeometry StationaryRotation KNConverse
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_raised_Maxwell_scalar_under_a_positive_rank_congruence_carries_two_inverse_metric_powers
    (g F J:FourMatrix) (d:ℝ) (dd:d≠0) (ug:IsUnit g.det) (uj:IsUnit J.det):
    emStressRaisedScalar (d • (J.transpose*g*J)) (J.transpose*F*J)=d⁻¹^2*emStressRaisedScalar g F:=by
  let u:=Units.mk0 d dd
  have inv:=Matrix.inv_smul' (A:=g) u ug
  change (d • g)⁻¹=d⁻¹ • g⁻¹ at inv
  have dgu:IsUnit (d • g).det:=by
    rw [Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ dd)).mul ug
  have ju:IsUnit (J.transpose*(d • g)*J).det:=by simp only [Matrix.det_mul,Matrix.det_transpose];exact (uj.mul dgu).mul uj
  have e:=emStressRaisedScalar_covariant (d • g) (J.transpose*(d • g)*J) F (J.transpose*F*J) J dgu ju uj rfl rfl
  rw [Matrix.mul_smul,Matrix.smul_mul] at e
  rw [e]
  have frob (r:ℝ) (B:FourMatrix):matrixFrobeniusRead (r • B) F=r*matrixFrobeniusRead B F:=by
    change (∑i:Ix4,∑j:Ix4,F i j*(r*B i j))=r*(∑i:Ix4,∑j:Ix4,F i j*B i j)
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold emStressRaisedScalar
  rw [inv,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,frob,pow_two]

theorem kn_actual_the_true_second_field_at_pi_over_two_has_an_old_physical_one_half_phase_whose_real_pull_has_no_dependent_boost
    (U:E→ℂ) (H:E→Two) (w:ℝ→E→V4) (x:E) (un:U x≠0):
    let t:=Real.pi/2
    let D:=registeredAngleD U t x
    let J:=actualRankA stationTime (w t x) D
    let a:= -(star (U x))/(2*U x)
    let K:FourMatrix:=Matrix.of (fun i j=>(a*H x i j).re)
    ‖a‖=1/2 ∧ readRealTwo (registeredAngleSecond U H w t) x=J.transpose*K*J:=by
  intro t D J a K
  have chi:chiAngle (U x) t=U x:=kn_sZero_actual_angle_uses_U _
  have c:cosAngle t=0:=by unfold t cosAngle;simp
  have s:sinAngle t=1:=by unfold t sinAngle;simp
  have same:denominator (U x) 0=U x:=by simp [denominator]
  have z:writtenAngleZSecond (U x) (H x) t=scaleForm (-(1:ℂ)/(2*U x)) (H x):=by
    funext i j
    unfold writtenAngleZSecond scaleForm
    rw [c,s,exact_auxiliary_secondZ (U x) 0 1 _ (same.symm ▸ un),same]
    ring
  have mx:registeredAngleSecond U H w t x=realFrameComplexPull J (scaleForm a (H x)):=by
    change scaleForm (star (chiAngle (U x) t)) (realFrameComplexPull J (writtenAngleZSecond (U x) (H x) t))=_
    rw [chi,z]
    unfold realFrameComplexPull
    rw [actual_pullConstant_scale,actual_pullConstant_scale]
    funext i j
    change (star (U x))*((-(1:ℂ)/(2*U x))*_) = a*_
    dsimp only [a]
    ring
  constructor
  · change ‖-(star (U x))/(2*U x)‖=1/2
    rw [norm_div,norm_neg,norm_star,norm_mul]
    norm_num
    field_simp [(norm_ne_zero_iff.mpr un)]
  · ext i j
    change ((registeredAngleSecond U H w t x) i j).re=_
    rw [mx]
    exact actual_rank_complex_as_real_Pull J (scaleForm a (H x)) i j

theorem kn_actual_the_registered_second_field_spacetime_invariant_is_an_old_regular_scalar_in_every_true_gauge_without_bounding_its_rank_change
    (g:Cov2) (U:E→ℂ) (H:E→Two) (w:ℝ→E→V4) (x:E) (un:U x≠0) (ug:IsUnit (g x).det)
    (normal:(∑i,stationTime i*w (Real.pi/2) x i)=1-registeredAngleD U (Real.pi/2) x):
    let t:=Real.pi/2
    let D:=registeredAngleD U t x
    let G:=registeredAngleMetric g U w t
    let B:=registeredAngleSecond U H w t
    let a:= -(star (U x))/(2*U x)
    let K:FourMatrix:=Matrix.of (fun i j=>(a*H x i j).re)
    ‖a‖=1/2 ∧ emStressRaisedScalar (G x) (readRealTwo B x)=D⁻¹^2*emStressRaisedScalar (g x) K:=by
  intro t D G B a K
  have dn:D≠0:=by change Complex.normSq (chiAngle (U x) t)≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr un).ne'
  let J:=actualRankA stationTime (w t x) D
  have uj:IsUnit J.det:=by rw [actual_rank_det _ _ _ dn normal];exact isUnit_iff_ne_zero.mpr (one_div_ne_zero dn)
  have r:=kn_actual_the_true_second_field_at_pi_over_two_has_an_old_physical_one_half_phase_whose_real_pull_has_no_dependent_boost U H w x un
  refine ⟨r.1,?_⟩
  have f:readRealTwo B x=J.transpose*K*J:=r.2
  rw [f]
  exact kn_actual_the_raised_Maxwell_scalar_under_a_positive_rank_congruence_carries_two_inverse_metric_powers (g x) K J D dn ug uj

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_registered_second_field_spacetime_invariant_is_an_old_regular_scalar_in_every_true_gauge_without_bounding_its_rank_change
