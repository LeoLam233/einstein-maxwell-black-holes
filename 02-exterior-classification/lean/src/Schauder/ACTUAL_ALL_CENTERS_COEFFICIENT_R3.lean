import TOD4_SCHAUDER_ACTUAL_UNIFORM_CHOLESKY_PRICE_R2
import TOD4_SCHAUDER_ACTUAL_FIXED_SCALE_COEFFICIENT_R2
import TOD4_SCHAUDER_ACTUAL_LOCAL_DATA_TRANSPORT

/-! A single family of Cholesky chart sizes and coefficient prices
serves every center in the original physical domain. All transports
read the actual, possibly varying principal tensor. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_normalized_frame_fit_in_true_ball
    (L : SpaceModel→L[ℝ]SpaceModel) (z : SpaceModel) (r U d : ℝ)
    (r₀ : 0<r) (hU : ‖L‖≤U)
    (R : 3*r*U<d) :
    MapsTo (fun x=>z+r • L x) (ball (0:SpaceModel) 3) (ball z d) := by
  intro x hx
  have n : ‖x‖≤3 := (by simpa only [mem_ball,dist_zero_right] using hx : ‖x‖<3).le
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos r₀]
  apply lt_of_le_of_lt _ R
  calc
    _ ≤ r*(‖L‖*‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L x) r₀.le
    _ ≤ r*(U*3) := mul_le_mul_of_nonneg_left
      (mul_le_mul hU n (norm_nonneg _) ((norm_nonneg L).trans hU)) r₀.le
    _ = 3*r*U := by ring

theorem actualGraph_every_scaled_frame_retains_one_coefficient_budget
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (z : SpaceModel) (U : Set SpaceModel)
    (α C M B : ℝ) (α₀ : 0≤α) (C₀ : 0≤C) (M₀ : 0≤M) (_B₀ : 0≤B)
    (r : ℝ) (r₀ : 0<r) (r₁ : r≤1)
    (P : Matrix Ix3 Ix3 ℝ) (hP : ∀ i j,|P i j|≤M)
    (L : SpaceModel→L[ℝ]SpaceModel) (LM : ‖L‖≤B)
    (a : MapsTo (fun x=>z+r • L x) (ball (0:SpaceModel) 2) U)
    (AH : ∀ i j,ActualGraphLocalScalarHolderBound U α C (fun x=>A x i j)) :
    ∀ i j,ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 2) α
      (9*M^2*C*(1+B^α)) (fun y=>actualGraphNormalizedCoefficient A P L z r y i j) := by
  let c := 9*M^2*C
  have c₀ : 0≤c := by dsimp [c]; positivity
  have t : r*‖L‖≤B := (mul_le_of_le_one_left (norm_nonneg _) r₁).trans LM
  have d₀ : 0≤r*‖L‖ := mul_nonneg r₀.le (norm_nonneg _)
  have p := Real.rpow_le_rpow d₀ t α₀
  have p' : c*(1+(r*‖L‖)^α)≤c*(1+B^α) :=
    mul_le_mul_of_nonneg_left (add_le_add_right p _) c₀
  have l (x y : SpaceModel) : ‖(z+r • L x)-(z+r • L y)‖≤ (r*‖L‖)*‖x-y‖ := by
    rw [add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos r₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L _) r₀.le
  intro i j
  have H := actualGraph_Holder_local_scalar_along_affine U (ball (0:SpaceModel) 2)
    (fun x=>z+r • L x) (fun x=>(P.transpose*A x*P) i j) c (r*‖L‖) α c₀ d₀ α₀ a l
    (actualGraph_Holder_local_congruence U α C M C₀ M₀ P hP A AH i j)
  exact actualGraph_Holder_local_mono_constant _ α _ _ p' _ H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_frame_fit_in_true_ball
#print axioms EMClassification.Tod4.actualGraph_every_scaled_frame_retains_one_coefficient_budget
