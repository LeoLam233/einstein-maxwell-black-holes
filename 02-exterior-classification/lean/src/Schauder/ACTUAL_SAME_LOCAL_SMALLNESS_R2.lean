import TOD4_SCHAUDER_ACTUAL_ONE_RADIUS
import TOD4_SCHAUDER_ACTUAL_SPATIAL_NORMALIZATION_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_SAME_EQUATION_R3

/-! On the one chosen normalization radius, the genuinely
localized original leading matrix is small in both prices.
The two tests use this same cutoff and physical chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_same_local_coefficient_radius_and_contractions
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (P : Matrix Ix3 Ix3 ℝ)
    (L : SpaceModel→L[ℝ]SpaceModel) (z : SpaceModel) (χ : SpaceModel→ℝ)
    (α R M C B K D : ℝ) (hα : 0<α) (hR : 0<R) (hM : 0≤M)
    (hC : 0≤C) (hB : 0≤B) (hK : 0≤K) (hD : 0≤D)
    (p : ∀ i j,|P i j|≤M) (unit : P.transpose*A z*P=1)
    (AH : ∀ x∈closedBall z R,∀ y∈closedBall z R,∀ i j,|A x i j-A y i j|≤C*‖x-y‖^α)
    (χs : ∀ x∉closedBall (0:SpaceModel) 2,χ x=0)
    (χb : ∀ x,|χ x|≤B) (χh : ∀ x y,|χ x-χ y|≤K*‖x-y‖^α) :
    ∃ r e : ℝ,0<r ∧ 0≤e ∧ 2*r*‖L‖<R ∧ 18*D*e<1 ∧ 9*e^2<1 ∧
    let Q := actualGraphNormalizedCoefficient A P L z r
    actualNewtonHolderMatrixBound α e (actualGraphCutSchauderB χ Q) := by
  let V := 9*M^2*C*‖L‖^α
  let E := B*(V*2^α)+B*V+K*(V*2^α)
  have hV : 0≤V := by dsimp [V]; positivity
  have hE : 0≤E := by
    dsimp only [E]
    exact add_nonneg (add_nonneg (mul_nonneg hB (mul_nonneg hV (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _))) (mul_nonneg hB hV))
      (mul_nonneg hK (mul_nonneg hV (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)))
  obtain ⟨r,hr,_,rR,s₁,s₂⟩ := actualGraph_choose_one_Schauder_radius α D E R ‖L‖
    hα hD hE hR (norm_nonneg _)
  let e := E*r^α
  refine ⟨r,e,hr,mul_nonneg hE (Real.rpow_nonneg hr.le _),rR,s₁,s₂,?_⟩
  intro Q
  have X (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) :
      z+r • L x∈closedBall z R := by
    have H : ‖x‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have b := mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm L x).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))) hr.le
    exact b.trans (by linarith only [rR])
  have S := actualGraph_normalized_coefficient_retains_scaled_Holder_price A P L z r α C M 2
    hr.le hα.le hC hM p unit (fun x hx y hy i j=>AH _ (X x hx) _ (X y hy) i j)
  dsimp only at S
  have N : 9*M^2*C*(r*‖L‖)^α=V*r^α := by
    rw [Real.mul_rpow hr.le (norm_nonneg _)]
    unfold V
    ring
  rw [N] at S
  have R₀ (x y : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2)
      (hy : y∈closedBall (0:SpaceModel) 2) (i j : Ix3) :
      |((1:Matrix Ix3 Ix3 ℝ) i j-Q x i j)-((1:Matrix Ix3 Ix3 ℝ) i j-Q y i j)|≤(V*r^α)*‖x-y‖^α := by
    rw [show ((1:Matrix Ix3 Ix3 ℝ) i j-Q x i j)-((1:Matrix Ix3 Ix3 ℝ) i j-Q y i j)=
      (Q y-Q x) i j by rw [Matrix.sub_apply]; ring]
    rw [←norm_sub_rev y x]
    exact S.2 y hy x hx i j
  have n₁ : 0≤V*r^α := mul_nonneg hV (Real.rpow_nonneg hr.le _)
  have H := actualGraph_cutoff_Holder_matrix_local_to_global (closedBall (0:SpaceModel) 2) χ
    (fun x i j=>(1:Matrix Ix3 Ix3 ℝ) i j-Q x i j) α B K ((V*r^α)*2^α) (V*r^α) hB hK
    (mul_nonneg n₁ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)) n₁ χs χb χh
    (fun x hx i j=>by simpa only [Matrix.sub_apply] using S.1 x hx (by norm_num) i j) (fun x hx y hy i j=>R₀ x y hx hy i j)
  have T : B*((V*r^α)*2^α)+B*(V*r^α)+K*((V*r^α)*2^α)=e := by
    unfold e E
    ring
  rw [T] at H
  exact H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_local_coefficient_radius_and_contractions
