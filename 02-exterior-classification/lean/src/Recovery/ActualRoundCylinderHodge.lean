import TOD2_REALIZATION_KN_S0_ACTUAL_PRODUCT_ELECTRIC_STRESS_R2
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import TOD4_LEVI_TABLE_R3
import integration_tod3.RecoveryActualRoundPreInverse

/-! Actual product Hodge form in the positive radial-spherical orientation.
The same physical metric and F₂ are read in the θ chart; q=-cos θ and the
corotating phase enter by their true Jacobian, not a rescaled Hodge convention. -/
namespace EMClassification.Tod3.Recovery
open KNConverse Tod4 Tod4.LeviTable Inverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def roundProductMagneticTwo : FourMatrix :=
  !![0,0,0,0;0,0,0,0;0,0,0,1;0,0,-1,0]

theorem actual_round_q_product_det
    (Δ q : ℝ) (d : Δ≠0) (h : q≠0) :
    (actualKNSeedProductMetric Δ q).det= -1 := by
  unfold actualKNSeedProductMetric
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  field_simp [d,h]

theorem actual_round_q_product_raised_electric
    (Δ q : ℝ) (d : Δ≠0) (h : q≠0) :
    let J := (actualKNSeedProductMetric Δ q)⁻¹
    (J*actualKNSeedElectricTwo)*J.transpose = -actualKNSeedElectricTwo := by
  dsimp only
  rw [kn_sZero_actual_product_metric_inverse Δ q d h]
  unfold actualKNSeedProductInverse
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [actualKNSeedElectricTwo,d]

theorem actual_round_q_product_electric_hodge
    (Δ q : ℝ) (d : Δ≠0) (h : q≠0) :
    physicalPointDual (actualKNSeedProductMetric Δ q) actualKNSeedElectricTwo 1=
      roundProductMagneticTwo := by
  unfold physicalPointDual
  rw [actual_round_q_product_det Δ q d h,actual_round_q_product_raised_electric Δ q d h]
  ext i j
  simp only [neg_neg,Real.sqrt_one,mul_one,signedHodgeMatrix]
  simp [Fin.sum_univ_four,actualKNSeedElectricTwo]
  fin_cases i <;> fin_cases j <;>
    norm_num [roundProductMagneticTwo,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps0123,eps0132,eps0213,eps0231,eps0312,eps0321,
      eps1023,eps1032,eps1203,eps1230,eps1302,eps1320,
      eps2013,eps2031,eps2103,eps2130,eps2301,eps2310,
      eps3012,eps3021,eps3102,eps3120,eps3201,eps3210]

def actualRoundQPhaseJacobian (a s : ℝ) : FourMatrix :=
  !![1,0,0,0;0,1,0,0;0,0,s,0;-a,0,0,1]

def actualRoundCylinderMetricMatrix (Δ a s : ℝ) : FourMatrix :=
  !![-Δ+a^2*s^2,0,0,-a*s^2;0,Δ⁻¹,0,0;0,0,1,0;-a*s^2,0,0,s^2]

def actualRoundCylinderMagneticMatrix (a s : ℝ) : FourMatrix :=
  !![0,0,a*s,0;0,0,0,0;-a*s,0,0,s;0,0,-s,0]

theorem actual_round_q_phase_jacobian_det (a s : ℝ) :
    (actualRoundQPhaseJacobian a s).det=s := by
  unfold actualRoundQPhaseJacobian
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix]

theorem actual_round_q_phase_metric_read (Δ a s : ℝ) (hs : s≠0) :
    actualRoundCylinderMetricMatrix Δ a s =
      (actualRoundQPhaseJacobian a s).transpose*
        actualKNSeedProductMetric Δ (s^2)*actualRoundQPhaseJacobian a s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualRoundQPhaseJacobian,actualRoundCylinderMetricMatrix,actualKNSeedProductMetric,
      Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp [hs]

theorem actual_round_q_phase_electric_read (a s : ℝ) :
    actualKNSeedElectricTwo =
      (actualRoundQPhaseJacobian a s).transpose*actualKNSeedElectricTwo*actualRoundQPhaseJacobian a s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualRoundQPhaseJacobian,actualKNSeedElectricTwo,Matrix.mul_apply,Fin.sum_univ_four]

theorem actual_round_q_phase_magnetic_read (a s : ℝ) :
    actualRoundCylinderMagneticMatrix a s =
      (actualRoundQPhaseJacobian a s).transpose*roundProductMagneticTwo*actualRoundQPhaseJacobian a s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualRoundQPhaseJacobian,actualRoundCylinderMagneticMatrix,roundProductMagneticTwo,
      Matrix.mul_apply,Fin.sum_univ_four]; ring

theorem actual_round_same_cylinder_hodge (Δ a s : ℝ) (d : Δ≠0) (sp : 0<s) :
    physicalPointDual (actualRoundCylinderMetricMatrix Δ a s) actualKNSeedElectricTwo 1=
      actualRoundCylinderMagneticMatrix a s := by
  let g := actualKNSeedProductMetric Δ (s^2)
  let g' := actualRoundCylinderMetricMatrix Δ a s
  let J := actualRoundQPhaseJacobian a s
  have si : s^2≠0 := pow_ne_zero _ sp.ne'
  have hg : g.det= -1 := actual_round_q_product_det Δ (s^2) d si
  have gg : g'=J.transpose*g*J := actual_round_q_phase_metric_read Δ a s sp.ne'
  have jdet : J.det=s := actual_round_q_phase_jacobian_det a s
  have gd : g'.det<0 := by
    rw [gg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,jdet,hg]
    nlinarith only [sq_pos_of_pos sp]
  have E := physicalPointDual_covariant g g' actualKNSeedElectricTwo actualKNSeedElectricTwo
    J 1 1 (Or.inl rfl) (Or.inl rfl) (by rw [hg]; norm_num) gd gg
      (actual_round_q_phase_electric_read a s) (by rw [jdet,one_mul,one_mul]; exact sp)
  rw [actual_round_q_product_electric_hodge Δ (s^2) d si,←actual_round_q_phase_magnetic_read] at E
  exact E

theorem actual_round_q_coordinate_derivative (ang : ℝ) :
    HasDerivAt (fun θ : ℝ=>-Real.cos θ) (Real.sin ang) ang := by
  change HasDerivAt (-Real.cos) (Real.sin ang) ang
  simpa only [neg_neg] using (Real.hasDerivAt_cos ang).neg

#print axioms actual_round_q_product_electric_hodge
#print axioms actual_round_q_phase_metric_read
#print axioms actual_round_same_cylinder_hodge
#print axioms actual_round_q_coordinate_derivative
end
end EMClassification.Tod3.Recovery