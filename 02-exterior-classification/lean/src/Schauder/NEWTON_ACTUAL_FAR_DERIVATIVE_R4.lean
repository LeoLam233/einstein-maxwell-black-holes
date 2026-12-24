import TOD4_SCHAUDER_NEWTON_ACTUAL_THIRD_R5
import Mathlib.Analysis.Calculus.MeanValue

/-! The exact third derivative pays the far-center cost in C30R's
Schauder estimate. The pointwise r^-4 is measured in the ambient
Euclidean length and holds for the same genuine K on the entire
segment away from the pole. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_coordinate_dot_le (x u : SpaceModel) :
    |∑ i : Ix3,x i*u i|≤‖x‖*‖u‖ := by
  have h : inner ℝ x u=(∑ i : Ix3,x i*u i) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply,mul_comm]
  rw [←h]
  exact abs_real_inner_le_norm x u

theorem actualNewton_q_rpow_length (x : SpaceModel) (a : ℝ) :
    graphNewtonQ x^a=‖x‖^(2*a) := by
  rw [graphNewtonQ_norm,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg x)]
  norm_num

theorem actualNewton_hessian_derivative_price (x u : SpaceModel) (i j : Ix3) (hx : x≠0) :
    |fderiv ℝ (fun y=>graphNewtonHessian y i j) x u| ≤
      (24*graphNewtonScale)*‖x‖^(-4:ℝ)*‖u‖ := by
  let r := ‖x‖
  let q := ‖u‖
  let s := ∑ k : Ix3,x k*u k
  let ε : ℝ := if i=j then 1 else 0
  have hr : 0<r := norm_pos_iff.mpr hx
  have hq : 0≤q := norm_nonneg _
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hε : |ε|≤1 := by unfold ε; split <;> norm_num
  have hs : |s|≤r*q := actualNewton_coordinate_dot_le x u
  have hxi : |x i|≤r := actualNewton_coordinate_abs_le_norm x i
  have hxj : |x j|≤r := actualNewton_coordinate_abs_le_norm x j
  have hui : |u i|≤q := actualNewton_coordinate_abs_le_norm u i
  have huj : |u j|≤q := actualNewton_coordinate_abs_le_norm u j
  have h54 : r^(-5:ℝ)*r=r^(-4:ℝ) := by
    calc
      _ = _ * r^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; norm_num
  have h76 : r^(-7:ℝ)*r=r^(-6:ℝ) := by
    calc
      _ = _ * r^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; norm_num
  have h65 : r^(-6:ℝ)*r=r^(-5:ℝ) := by
    calc
      _ = _ * r^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; norm_num
  have b1 : 3*r^(-5:ℝ) * |s| * |ε|≤3*r^(-4:ℝ)*q := by
    calc
      _ ≤ 3*r^(-5:ℝ)*(r*q)*1 := by gcongr
      _ = _ := by calc _ = 3*(r^(-5:ℝ)*r)*q := by ring
                       _ = _ := by rw [h54]
  have b2 : 15*r^(-7:ℝ) * |s| * |x i| * |x j|≤15*r^(-4:ℝ)*q := by
    calc
      _ ≤ 15*r^(-7:ℝ)*(r*q)*r*r := by gcongr
      _ = _ := by
        calc _ = 15*(((r^(-7:ℝ)*r)*r)*r)*q := by ring
             _ = _ := by rw [h76,h65,h54]
  have b3 : 3*r^(-5:ℝ) * |u i| * |x j|≤3*r^(-4:ℝ)*q := by
    calc
      _ ≤ 3*r^(-5:ℝ)*q*r := by gcongr
      _ = _ := by calc _ = 3*(r^(-5:ℝ)*r)*q := by ring
                       _ = _ := by rw [h54]
  have b4 : 3*r^(-5:ℝ) * |x i| * |u j|≤3*r^(-4:ℝ)*q := by
    calc
      _ ≤ 3*r^(-5:ℝ)*r*q := by gcongr
      _ = _ := by calc _ = 3*(r^(-5:ℝ)*r)*q := by ring
                       _ = _ := by rw [h54]
  have h5 : graphNewtonQ x^(-(5/2):ℝ)=r^(-5:ℝ) := by
    rw [actualNewton_q_rpow_length]
    norm_num [r]
  have h7 : graphNewtonQ x^(-(7/2):ℝ)=r^(-7:ℝ) := by
    rw [actualNewton_q_rpow_length]
    norm_num [r]
  rw [actualNewton_hessian_off_pole_third x u i j hx]
  dsimp only
  rw [h5,h7,abs_mul,abs_of_nonneg hc]
  have hTri (a b c d : ℝ) : |-a+b-c-d|≤|a|+|b|+|c|+|d| := by
    repeat rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (by rw [abs_neg])) (by rw [abs_neg]))) (by rw [abs_neg]))
  refine (mul_le_mul_of_nonneg_left (hTri _ _ _ _) hc).trans ?_
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3),
    abs_of_nonneg (by norm_num : (0:ℝ)≤15),abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  change graphNewtonScale*(3*r^(-5:ℝ) * |s| * |ε|+15*r^(-7:ℝ) * |s| * |x i| * |x j|+
    3*r^(-5:ℝ) * |u i| * |x j|+3*r^(-5:ℝ) * |x i| * |u j|) ≤ _
  have hb := add_le_add (add_le_add (add_le_add b1 b2) b3) b4
  refine (mul_le_mul_of_nonneg_left hb hc).trans_eq ?_
  change _ = 24*graphNewtonScale*r^(-4:ℝ)*q
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_coordinate_dot_le
#print axioms EMClassification.Tod4.actualNewton_q_rpow_length
#print axioms EMClassification.Tod4.actualNewton_hessian_derivative_price
