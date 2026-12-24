import TOD4_SCHAUDER_ACTUAL_SAME_LOCAL_SMALLNESS_R2
import TOD4_SCHAUDER_ACTUAL_UNIFORM_RELATIVE_SCALE

/-! On the one imposed common relative physical radius,
the real Cholesky-normalized coefficient satisfies the
same two smallness prices on every chosen center. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_normalized_cutoff_coefficient_on_any_paid_radius
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (P : Matrix Ix3 Ix3 ℝ)
    (L : SpaceModel→L[ℝ]SpaceModel) (z : SpaceModel) (χ : SpaceModel→ℝ)
    (α R r M C B K U : ℝ) (hα : 0≤α) (hr : 0<r)
    (hM : 0≤M) (hC : 0≤C) (hB : 0≤B) (hK : 0≤K) (hU : ‖L‖≤U)
    (rR : 2*r*U≤R)
    (p : ∀ i j,|P i j|≤M) (unit : P.transpose*A z*P=1)
    (AH : ∀ x∈closedBall z R,∀ y∈closedBall z R,∀ i j,|A x i j-A y i j|≤C*‖x-y‖^α)
    (χs : ∀ x∉closedBall (0:SpaceModel) 2,χ x=0)
    (χb : ∀ x,|χ x|≤B) (χh : ∀ x y,|χ x-χ y|≤K*‖x-y‖^α) :
    let V := 9*M^2*C*U^α
    let e := (B*(V*2^α)+B*V+K*(V*2^α))*r^α
    let Q := actualGraphNormalizedCoefficient A P L z r
    0≤e ∧ actualNewtonHolderMatrixBound α e (actualGraphCutSchauderB χ Q) := by
  intro V e Q
  have U₀ : 0≤U := (norm_nonneg _).trans hU
  have V₀ : 0≤V := by dsimp only [V]; positivity
  have nz : 0≤V*r^α := by positivity
  have tq : 0≤(2:ℝ)^α := Real.rpow_nonneg (by norm_num) _
  have X (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) : z+r • L x∈closedBall z R := by
    have H : ‖x‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    calc
      _ ≤ r*(‖L‖*‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L x) hr.le
      _ ≤ r*(U*2) := mul_le_mul_of_nonneg_left (mul_le_mul hU H (norm_nonneg _) U₀) hr.le
      _ = 2*r*U := by ring
      _ ≤ R := rR
  have S := actualGraph_normalized_coefficient_retains_scaled_Holder_price A P L z r α C M 2
    hr.le hα hC hM p unit (fun x hx y hy i j=>AH _ (X x hx) _ (X y hy) i j)
  have Z : 9*M^2*C*(r*‖L‖)^α≤V*r^α := by
    rw [Real.mul_rpow hr.le (norm_nonneg _)]
    calc
      _ = (9*M^2*C)*‖L‖^α*r^α := by ring
      _ ≤ (9*M^2*C)*U^α*r^α := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hU hα) (by positivity)) (Real.rpow_nonneg hr.le _)
  have zd (x y : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2)
      (hy : y∈closedBall (0:SpaceModel) 2) (i j : Ix3) :
      |((1:Matrix Ix3 Ix3 ℝ) i j-Q x i j)-((1:Matrix Ix3 Ix3 ℝ) i j-Q y i j)|≤(V*r^α)*‖x-y‖^α := by
    rw [show ((1:Matrix Ix3 Ix3 ℝ) i j-Q x i j)-((1:Matrix Ix3 Ix3 ℝ) i j-Q y i j)=
      (Q y-Q x) i j by rw [Matrix.sub_apply]; ring]
    exact ((S.2 y hy x hx i j).trans (mul_le_mul_of_nonneg_right Z (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq
      (by rw [norm_sub_rev])
  have zs (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) (i j : Ix3) :
      |(1:Matrix Ix3 Ix3 ℝ) i j-Q x i j|≤(V*r^α)*2^α := by
    have T := S.1 x hx (by norm_num : (0:ℝ)≤2) i j
    have E : |(1:Matrix Ix3 Ix3 ℝ) i j-Q x i j|≤(9*M^2*C*(r*‖L‖)^α)*2^α := by
      simpa only [Matrix.sub_apply] using T
    exact E.trans (mul_le_mul_of_nonneg_right Z tq)
  have H := actualGraph_cutoff_Holder_matrix_local_to_global (closedBall (0:SpaceModel) 2) χ
    (fun x i j=>(1:Matrix Ix3 Ix3 ℝ) i j-Q x i j) α B K ((V*r^α)*2^α) (V*r^α) hB hK
    (mul_nonneg nz tq) nz χs χb χh zs (fun x hx y hy i j=>zd x y hx hy i j)
  have T : B*((V*r^α)*2^α)+B*(V*r^α)+K*((V*r^α)*2^α)=e := by dsimp [e]; ring
  rw [T] at H
  exact ⟨by dsimp [e]; positivity,H⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_cutoff_coefficient_on_any_paid_radius
