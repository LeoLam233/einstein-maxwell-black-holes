import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! C30R local normalization: the leading tensor is changed in
the actual spatial affine coordinates using the same fixed
normalizing frame at the center. The C^α small factor is the
original r^α, including every entry of the true error matrix. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators
noncomputable section

def actualGraphNormalizedCoefficient
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (P : Matrix Ix3 Ix3 ℝ)
    (L : SpaceModel→L[ℝ]SpaceModel) (z : SpaceModel) (r : ℝ) (y : SpaceModel) :
    Matrix Ix3 Ix3 ℝ := P.transpose*A (z+r • L y)*P

theorem actualGraph_normalized_spatial_congruence_price
    (A P : Matrix Ix3 Ix3 ℝ) (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (a : ∀ i j,|A i j|≤C) (p : ∀ i j,|P i j|≤M) (i j : Ix3) :
    |(P.transpose*A*P) i j|≤9*M^2*C := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Ix3,|(P.transpose*A) i k*P k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Ix3,(3*M*C)*M := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul _ (p k j) (abs_nonneg _) (by positivity)
      rw [Matrix.mul_apply]
      calc
        _ ≤ ∑ l : Ix3,|P.transpose i l*A l k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Ix3,M*C := Finset.sum_le_sum (fun l _=>by
          rw [abs_mul,Matrix.transpose_apply]
          exact mul_le_mul (p l i) (a l k) (abs_nonneg _) hM)
        _ = _ := by simp; ring
    _ = _ := by simp; ring

theorem actualGraph_normalized_coefficient_retains_scaled_Holder_price
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (P : Matrix Ix3 Ix3 ℝ)
    (L : SpaceModel→L[ℝ]SpaceModel) (z : SpaceModel) (r α C M R : ℝ)
    (hr : 0≤r) (hα : 0≤α) (hC : 0≤C) (hM : 0≤M)
    (hP : ∀ i j,|P i j|≤M)
    (unit : P.transpose*A z*P=1)
    (bound : ∀ x∈closedBall (0:SpaceModel) R,∀ y∈closedBall (0:SpaceModel) R,∀ i j,
      |A (z+r • L x) i j-A (z+r • L y) i j|≤C*‖(z+r • L x)-(z+r • L y)‖^α) :
    let Q := actualGraphNormalizedCoefficient A P L z r
    let D := 9*M^2*C*(r*‖L‖)^α
    (∀ x∈closedBall (0:SpaceModel) R,0≤R→∀ i j,|((1:Matrix Ix3 Ix3 ℝ)-Q x) i j|≤D*R^α) ∧
    ∀ x∈closedBall (0:SpaceModel) R,∀ y∈closedBall (0:SpaceModel) R,∀ i j,
      |(Q x-Q y) i j|≤D*‖x-y‖^α := by
  intro Q D
  have d (x y : SpaceModel) :
      ‖(z+r • L x)-(z+r • L y)‖≤(r*‖L‖)*‖x-y‖ := by
    rw [add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L (x-y)) hr
  have h (x y : SpaceModel) (hx : x∈closedBall (0:SpaceModel) R)
      (hy : y∈closedBall (0:SpaceModel) R) (i j : Ix3) :
      |(Q x-Q y) i j|≤D*‖x-y‖^α := by
    have E : Q x-Q y=P.transpose*(A (z+r • L x)-A (z+r • L y))*P := by
      unfold Q actualGraphNormalizedCoefficient
      noncomm_ring
    rw [E]
    have a (i j : Ix3) : |(A (z+r • L x)-A (z+r • L y)) i j|≤C*((r*‖L‖)*‖x-y‖)^α :=
      (bound x hx y hy i j).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (d x y) hα) hC)
    have H := actualGraph_normalized_spatial_congruence_price _ P _ M
      (by positivity) hM a hP i j
    exact H.trans_eq (by
      rw [Real.mul_rpow (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)]
      unfold D
      ring)
  refine ⟨?_,fun x hx y hy i j=>h x y hx hy i j⟩
  intro x hx hR i j
  have E : Q 0=1 := by simpa only [Q,actualGraphNormalizedCoefficient,map_zero,smul_zero,add_zero] using unit
  have H := h x 0 hx (mem_closedBall_self hR) i j
  rw [E,Matrix.sub_apply,sub_zero] at H
  have normX : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx
  rw [Matrix.sub_apply,abs_sub_comm]
  exact H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) normX hα) (by positivity))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_spatial_congruence_price
#print axioms EMClassification.Tod4.actualGraph_normalized_coefficient_retains_scaled_Holder_price
