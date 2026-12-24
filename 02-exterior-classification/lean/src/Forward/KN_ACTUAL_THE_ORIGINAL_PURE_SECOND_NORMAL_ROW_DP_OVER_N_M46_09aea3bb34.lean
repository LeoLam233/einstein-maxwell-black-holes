import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40
import TOD2_FORWARD_KN_ACTUAL_THE_TIME_ROW_OF_THE_ORIGINAL_INVERSE_ADM_METRIC_IS_DETERMINED_BY_THE_MEASURED_PHYSICAL_SHIFT_WITHOUT_AN_INVERSE_LAPSE_REGISTER_M43

/-! An oriented tetrad test of the magnetic field is an all-velocity
normal contraction of the SAME imaginary part, irrespective of the
frame orientation sign. The true electric contraction is dp/N. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_single_invertible_adapted_zero_magnetic_frame_tests_the_one_true_normal_against_every_coordinate_velocity
    (J C:FourMatrix) (inv:IsUnit J.det) (sk:C.transpose= -C) (row:∀i:Ix3,(J.transpose*C*J) 0 i.succ=0)
    (v:Ix4→ℝ):frameTwoEval C v (J *ᵥ frameUnit 0)=0 := by
  let M:=J.transpose*C*J
  have alt:M.transpose= -M:=norm_actual_two_matrix_pull_preserves_alternating J C sk
  have col (k:Ix4):M k 0=0:=by
    refine Fin.cases ?_ (fun j=>?_) k
    · have e:M 0 0= -M 0 0:=congrFun (congrFun alt 0) 0
      linarith only [e]
    · have e:M j.succ 0= -M 0 j.succ:=congrFun (congrFun alt 0) j.succ
      exact e.trans ((congrArg Neg.neg (show M 0 j.succ=0 from row j)).trans neg_zero)
  let b:=J⁻¹ *ᵥ v
  have ev:J *ᵥ b=v:=by change J *ᵥ (J⁻¹ *ᵥ v)=_;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,Matrix.one_mulVec]
  calc
    frameTwoEval C v (J *ᵥ frameUnit 0)=frameTwoEval M b (frameUnit 0):=by rw [frameTwoEval_pull,ev]
    _=0:=by rw [frameTwoEval_contraction];simp [col]

theorem kn_actual_the_measured_rotating_source_gives_dp_over_lapse_and_zero_magnetic_contraction_on_its_own_unit_normal_before_identifying_the_mass_gap
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let p:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
      ∀y∈Ω,let n:=(restMassTrueGraphNormal G y).ofLp
        let N:=restMassTrueGraphLapse G y
        (∀v:Ix4→ℝ,frameTwoEval (readImagTwo B y) v n=0) ∧
        ∀i:Ix3,frameTwoEval (readRealTwo B y) (frameUnit i.succ) n=chartPartial p y i.succ/N := by
  intro U D w W G A B Ω₀ p measured y hy n N
  obtain ⟨dual,_,_,sk,sp,tm⟩:=kn_actual_the_original_rotating_Gauss_cost_on_native_nonradial_windows_forces_both_spatial_vanish_and_true_potential_derivative_of_the_closed_second_field Ω g Er Φ F H P b safe s sgn measured y hy
  obtain ⟨J,K,X,a,j,p₀,m,gj,js,j0,jS,jn,np,nm,mp,mass,iv,cv,zero⟩:=measured y hy
  have mag:actualPairMagneticWritten G (readRealTwo B) y J s=0:=(actual_same_paired_defect_zero_erases_original_fields _ zero).2.2.2.2
  let C:=readImagTwo B y
  have ce:physicalPointDual (G y) (readRealTwo B y) s=s • C:=by
    ext i k
    rw [physicalPointDual_eq_coord,dual.1]
    rfl
  have mh (k:Ix3):(J.transpose*C*J) 0 k.succ=0:=by
    have e:=congrFun mag k
    change -((J.transpose*physicalPointDual (G y) (readRealTwo B y) s*J) 0 k.succ)=0 at e
    rw [ce,Matrix.mul_smul,Matrix.smul_mul] at e
    change -(s*(J.transpose*C*J) 0 k.succ)=0 at e
    exact (mul_eq_zero.mp (neg_eq_zero.mp e)).resolve_left (right_ne_zero_of_mul (show s*s≠0 by rcases sgn with rfl|rfl <;> norm_num))
  have ws:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P b safe s sgn measured
  have un:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy (safe y hy)
  have sb:skew (B y):=(actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws.1 (fun z _=>ws.2.1 z) ws.2.2.1 y hy un).2.2.2.2
  have ca:C.transpose= -C:=by
    ext i k
    exact congrArg Complex.im (sb k i)
  have ju:IsUnit J.det:=isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul js.ne')
  have n0:n 0=N⁻¹:=by
    calc n 0=(J *ᵥ frameUnit 0) 0:=(congrFun jn 0).symm
         _=J 0 0:=by simp [frameUnit,Pi.single_apply,Matrix.mulVec,dotProduct,mul_ite]
         _=N⁻¹:=j0
  refine ⟨?_,?_⟩
  · intro v
    have e: J *ᵥ frameUnit 0=n:=jn
    change frameTwoEval C v n=0
    rw [←e]
    exact kn_actual_a_single_invertible_adapted_zero_magnetic_frame_tests_the_one_true_normal_against_every_coordinate_velocity J C ju ca mh v
  · intro i
    have r:frameTwoEval (readRealTwo B y) (frameUnit i.succ) n=∑k:Ix4,(readRealTwo B y) i.succ k*n k:=by
      simp [frameTwoEval,frameUnit,Pi.single_apply,Matrix.mulVec,dotProduct,ite_mul]
    have sz:∀k:Ix3,readRealTwo B y i.succ k.succ=0:=fun k=>sp i k
    have time:readRealTwo B y i.succ 0=chartPartial p y i.succ:=by
      change readRealTwo B y i.succ 0=fderiv ℝ p y (eAxis i.succ)
      exact (sk i.succ 0).trans ((congrArg Neg.neg (tm i)).trans (neg_neg _))
    rw [r,Fin.sum_univ_succ,time,n0]
    simp only [sz,zero_mul,Finset.sum_const_zero,add_zero,div_eq_mul_inv]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_measured_rotating_source_gives_dp_over_lapse_and_zero_magnetic_contraction_on_its_own_unit_normal_before_identifying_the_mass_gap
