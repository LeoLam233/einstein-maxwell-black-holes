import TOD2_FORWARD_KN_ACTUAL_THE_NORMALIZED_POLAR_BASE_AND_MASS_LATITUDE_TANGENT_MAP_ARE_ONE_GENUINE_SMOOTH_COORDINATE_CHANGE_M37
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_CYLINDER_RADIUS_AND_LOG_POTENTIAL_YIELD_THE_THREE_NORMAL_ELECTRIC_READINGS_IN_ITS_TRUE_POLAR_COORDINATES_M36
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_DEVELOPED_SHIFT_AND_ITS_PHYSICAL_CURL_DETERMINE_ONE_GLOBAL_SIGNED_SPIN_AXIS_AND_ALL_ANGULAR_HEIGHTS_M33
import TOD2_FORWARD_KN_ACTUAL_THE_INVERSE_FOUR_CHART_AND_EVERY_TANGENT_JET_ARE_ORIGINAL_FLOW_SECTION_AND_DEVELOPED_ORBIT_EXPRESSIONS_M31
import integration_tod3.RecoveryActualRoundAngularChart

/-! The polar germ of the developed source map is not an extra register:
the definition of the genuine raw back-chart already yields c+R(rho n).
It lands in the actual radial exterior over the WHOLE nonpolar room, so
the arbitrary off-region continuation of the inverse is never evaluated. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry KNConverse ConverseGlue RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
local notation "E" => SpaceTimeModel

theorem kn_actual_forward_normalized_polar_back_chart_returns_the_true_radial_developed_point_and_not_its_off_region_default
    {B:Type*} [TopologicalSpace B] (P:KNConverse.Parameters) (m d:ℝ)
    (mp:0<m) (d0:0≤d) (pm:P.M=m) (o:B) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (Q:B≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (y:E) (rd:d<axisRead 1 y-1) (angle:axisRead 2 y∈Ioo 0 Real.pi):
    let r:=axisRead 1 y
    let θ:=axisRead 2 y
    let φ:=axisRead 3 y
    let n:=WithLp.toLp 2 (actualRoundAngularPoint θ φ)
    let ρ:=knActualUnitRoundConeRadius d r
    let z:=knActualUnitPolarToNativeQ m y
    let x:=restActualGraphProjection (knActualQToShiftedCartesian P z)
    let v:=knActualPhysicalCartesianToDevelopedLabels m (actualRoundLapseScale d) d c A x
    v=c+A.symm (ρ • n) ∧ v∈actualRecoveryRadialExterior c (actualRoundInnerRadius d) ∧
      (Q (knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q v)).val=c+A.symm (ρ • n) := by
  intro r θ φ n ρ z x v
  have sp:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi angle.1 angle.2
  have ns:knActualPositiveLatRadius (-Real.cos θ)=Real.sin θ:=by
    change Real.sqrt (1-(-Real.cos θ)^2)=Real.sin θ
    rw [show 1-(-Real.cos θ)^2=Real.sin θ^2 by nlinarith only [Real.sin_sq_add_cos_sq θ],Real.sqrt_sq sp.le]
  have az:knActualPositiveLatSphere (-Real.cos θ) φ=actualRoundAngularPoint θ φ:=by
    funext i
    fin_cases i <;> simp [knActualPositiveLatSphere,actualRoundAngularPoint,ns]
  have n1:‖n‖=1:=by
    have h:(‖n‖:ℝ)^2=1:=(real_inner_self_eq_norm_sq n).symm.trans
      ((kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot n n).trans (actual_round_angular_metric_all_slots θ φ).1)
    nlinarith only [h,norm_nonneg n]
  have zx:x=(m*(r-1)) • n:=by
    have zread:=kn_actual_dimensionless_polar_chart_read m y
    apply PiLp.ext
    intro i
    change ((axisRead 0 z)*(eAxis 0 i.succ)+(axisRead 1 z-P.M)*knActualPositiveLatSphere (axisRead 2 z) (axisRead 3 z) i)=_
    rw [show eAxis 0 i.succ=(0:ℝ) by simp [eAxis],mul_zero,zero_add,pm]
    have r1:axisRead 1 z=m*r:=by rw [show z=_ from zread];rfl
    have q2:axisRead 2 z= -Real.cos θ:=by rw [show z=_ from zread];rfl
    have q3:axisRead 3 z=φ:=by rw [show z=_ from zread];rfl
    rw [r1,q2,q3,az]
    change (m*r-m)*actualRoundAngularPoint θ φ i=m*(r-1)*actualRoundAngularPoint θ φ i
    ring
  have rp:0<r-1:=d0.trans_lt rd
  have zpos:0<m*(r-1):=mul_pos mp rp
  have normx:‖x‖=m*(r-1):=by rw [zx,norm_smul,Real.norm_of_nonneg zpos.le,n1,mul_one]
  have rval:knActualDevelopedFromDimensionalR m (actualRoundLapseScale d) d ‖x‖=ρ:=by
    rw [normx]
    change ((m*(r-1))/m+Real.sqrt (((m*(r-1))/m)^2-d^2))/actualRoundLapseScale d=_
    rw [show m*(r-1)/m=r-1 by field_simp]
    rfl
  have addr:v=c+A.symm (ρ • n):=by
    change c+A.symm ((knActualDevelopedFromDimensionalR m (actualRoundLapseScale d) d ‖x‖/‖x‖) • x)=_
    rw [rval,normx,zx,smul_smul,div_mul_cancel₀ _ zpos.ne']
  have gap:actualRoundInnerRadius d<ρ:=by
    change d/actualRoundLapseScale d<(r-1+knActualUnitRoundLapse d r)/actualRoundLapseScale d
    exact div_lt_div_of_pos_right (lt_of_lt_of_le rd (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (actual_round_lapse_scale_positive d)
  have ρp:0<ρ:=((actual_round_inner_radius_cases d d0).2.2).trans_lt gap
  have inside:v∈actualRecoveryRadialExterior c (actualRoundInnerRadius d):=by
    change actualRoundInnerRadius d<dist v c
    rw [addr,dist_eq_norm,add_sub_cancel_left,A.symm.norm_map,norm_smul,Real.norm_of_nonneg ρp.le,n1,mul_one]
    exact gap
  refine ⟨addr,inside,?_⟩
  rw [knActualGlobalRoundOrbitInverse,dite_eq_left inside,Q.apply_symm_apply]
  exact addr

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_forward_normalized_polar_back_chart_returns_the_true_radial_developed_point_and_not_its_off_region_default
