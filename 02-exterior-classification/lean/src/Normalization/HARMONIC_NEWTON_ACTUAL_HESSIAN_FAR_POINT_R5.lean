import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_GRADIENT_FAR_R8
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DERIVATIVE_R4

/-! Off-pole Newton Hessian on the genuine translated far tail. -/
namespace EMClassification
open Tod4 Tod3.RestNewton MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_hessian_kernel_pointwise
    (z:SpaceModel) (i j:Ix3) (h:z≠0) :
    |graphNewtonHessian z i j|≤4*graphNewtonScale*‖z‖^(-3:ℝ) := by
  let r := ‖z‖
  let a := graphNewtonScale
  let e : ℝ := if i=j then 1 else 0
  have rp : 0<r := norm_pos_iff.mpr h
  have a0 : 0≤a := by unfold a graphNewtonScale;positivity
  have E : |e|≤1 := by by_cases hh:i=j <;> simp [e,hh]
  have t3 : (graphNewtonQ z)^(-(3/2):ℝ)=r^(-3:ℝ) := by
    rw [actualNewton_q_rpow_length]
    unfold r
    norm_num
  have t5 : (graphNewtonQ z)^(-(5/2):ℝ)=r^(-5:ℝ) := by
    rw [actualNewton_q_rpow_length]
    unfold r
    norm_num
  have H : |z i*z j|≤r*r := by
    rw [abs_mul]
    exact mul_le_mul
      (actualNewton_coordinate_abs_le_norm z i) (actualNewton_coordinate_abs_le_norm z j)
      (abs_nonneg _) rp.le
  have P : r^(-5:ℝ)*(r*r)=r^(-3:ℝ) := by
    rw [←pow_two,←Real.rpow_two,←Real.rpow_add rp]
    norm_num
  unfold graphNewtonHessian
  rw [t3,t5,mul_assoc (3*r^(-5:ℝ))]
  change |a*(r^(-3:ℝ)*e-3*r^(-5:ℝ)*(z i*z j))|≤4*a*r^(-3:ℝ)
  rw [abs_mul,abs_of_nonneg a0]
  calc
    _ ≤ a*(|r^(-3:ℝ)*e|+|3*r^(-5:ℝ)*(z i*z j)|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) a0
    _ ≤ a*(r^(-3:ℝ)+3*(r^(-5:ℝ)*(r*r))) := by
      rw [abs_mul (r^(-3:ℝ)),abs_of_nonneg (Real.rpow_nonneg rp.le _),
        abs_mul (3*r^(-5:ℝ)),abs_of_nonneg (by positivity : 0≤3*r^(-5:ℝ)),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ a0
      have Ee : r^(-3:ℝ)*|e|≤r^(-3:ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left E (Real.rpow_nonneg rp.le (-3))
      have HH := mul_le_mul_of_nonneg_left H (show 0≤3*r^(-5:ℝ) by positivity)
      exact add_le_add Ee (by simpa only [mul_assoc] using HH)
    _ = _ := by rw [P];ring

theorem norm_actual_harmonic_hessian_kernel_far_point
    (x y:SpaceModel) (i j:Ix3) (h0:0<‖y‖) (H:2*‖x‖≤‖y‖) :
    |graphNewtonHessian (x-y) i j|≤32*graphNewtonScale*‖y‖^(-3:ℝ) := by
  have T := norm_sub_le x (x-y)
  rw [show x-(x-y)=y by abel] at T
  have B : ‖y‖/2≤‖x-y‖ := by linarith only [T,H]
  have P : 0<‖y‖/2 := half_pos h0
  have Z : x-y≠0 := norm_pos_iff.mp (P.trans_le B)
  have S : (‖y‖/2)^(-3:ℝ)=8*‖y‖^(-3:ℝ) := by
    rw [show ‖y‖/2=(1/2:ℝ)*‖y‖ by ring,
      Real.mul_rpow (by norm_num : 0≤(1/2:ℝ)) h0.le]
    have v : (1/2:ℝ)^(-3:ℝ)=8 := by
      rw [show (-3:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg (by norm_num : 0≤(1/2:ℝ)),
        show (1/2:ℝ)^(3:ℝ)=(1/2:ℝ)^3 by exact Real.rpow_natCast _ 3]
      norm_num
    rw [v]
  calc
    _≤4*graphNewtonScale*‖x-y‖^(-3:ℝ) := norm_actual_harmonic_hessian_kernel_pointwise _ i j Z
    _≤4*graphNewtonScale*(‖y‖/2)^(-3:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos P B (by norm_num))
        (by unfold graphNewtonScale; positivity)
    _=_ := by rw [S];ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_hessian_kernel_pointwise
#print axioms EMClassification.norm_actual_harmonic_hessian_kernel_far_point
