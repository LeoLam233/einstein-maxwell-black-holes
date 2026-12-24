import TOD4_SCHAUDER_ACTUAL_SAME_LOCAL_SMALLNESS_R2

/-! One true normalizing chart works for all coefficient matrices
in a converging family. The small center error is paid in the
same localized global Hölder norm as the oscillation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1900000 in
theorem actualGraph_same_Schauder_radius_with_uniform_center_errors
    (A : ℕ→SpaceModel→Matrix Ix3 Ix3 ℝ) (A₀ : Matrix Ix3 Ix3 ℝ)
    (P : Matrix Ix3 Ix3 ℝ) (L : SpaceModel→L[ℝ]SpaceModel) (z : SpaceModel) (χ : SpaceModel→ℝ)
    (α R M C B K D : ℝ) (hα : 0<α) (hR : 0<R) (hM : 0≤M)
    (hC : 0≤C) (hB : 0≤B) (hK : 0≤K) (hD : 0≤D)
    (p : ∀ i j,|P i j|≤M) (unit : P.transpose*A₀*P=1)
    (AH : ∀ n x,x∈closedBall z R→∀ y∈closedBall z R,∀ i j,|A n x i j-A n y i j|≤C*‖x-y‖^α)
    (lim : ∀ i j,Tendsto (fun n=>(P.transpose*A n z*P) i j) atTop (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j)))
    (χs : ∀ x∉closedBall (0:SpaceModel) 2,χ x=0)
    (χb : ∀ x,|χ x|≤B) (χh : ∀ x y,|χ x-χ y|≤K*‖x-y‖^α) :
    ∃ r e : ℝ,0<r ∧ 0≤e ∧ 2*r*‖L‖<R ∧ 18*D*e≤1/2 ∧ 9*e^2<1 ∧
      ∀ᶠ n in atTop,actualNewtonHolderMatrixBound α e
        (actualGraphCutSchauderB χ (actualGraphNormalizedCoefficient (A n) P L z r)) := by
  let V := 9*M^2*C*‖L‖^α
  let Z := V*2^α+1
  let E := B*Z+B*V+K*Z
  have V₀ : 0≤V := by dsimp [V]; positivity
  have Z₀ : 0≤Z := add_nonneg (mul_nonneg V₀ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)) zero_le_one
  have E₀ : 0≤E := add_nonneg (add_nonneg (mul_nonneg hB Z₀) (mul_nonneg hB V₀)) (mul_nonneg hK Z₀)
  obtain ⟨r,hr,_,rR,s₁,s₂⟩ := actualGraph_choose_one_Schauder_radius α (2*D) E R ‖L‖
    hα (by positivity) E₀ hR (norm_nonneg _)
  let e := E*r^α
  have hrα : 0<r^α := Real.rpow_pos_of_pos hr _
  have E' : 18*D*e≤1/2 := by
    change 18*D*(E*r^α)≤1/2
    nlinarith only [s₁]
  have center : ∀ᶠ n in atTop,∀ i j,|((1:Matrix Ix3 Ix3 ℝ) i j-(P.transpose*A n z*P) i j)|≤r^α := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    filter_upwards [(lim i j).eventually (Metric.ball_mem_nhds _ hrα)] with n h
    rw [Real.dist_eq,abs_sub_comm] at h
    exact h.le
  refine ⟨r,e,hr,mul_nonneg E₀ hrα.le,rR,E',s₂,?_⟩
  filter_upwards [center] with n nC
  let a := fun x=>z+r • L x
  let Q := actualGraphNormalizedCoefficient (A n) P L z r
  let A' := fun x=>A n x-A n z+A₀
  let Q' := actualGraphNormalizedCoefficient A' P L z r
  have U : P.transpose*A' z*P=1 := by change P.transpose*(A n z-A n z+A₀)*P=1; rw [sub_self,zero_add,unit]
  have inside (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) : a x∈closedBall z R := by
    have H : ‖x‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    rw [mem_closedBall,dist_eq_norm,show a x-z=r • L x by simp [a],norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have b := mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm L x).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))) hr.le
    exact b.trans (by linarith only [rR])
  have C' (x y : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2)
      (hy : y∈closedBall (0:SpaceModel) 2) (i j : Ix3) :
      |A' (a x) i j-A' (a y) i j|≤C*‖a x-a y‖^α := by
    change |(A n (a x) i j-A n z i j+A₀ i j)-(A n (a y) i j-A n z i j+A₀ i j)|≤_
    rw [show (A n (a x) i j-A n z i j+A₀ i j)-(A n (a y) i j-A n z i j+A₀ i j)=
      A n (a x) i j-A n (a y) i j by ring]
    exact AH n _ (inside x hx) _ (inside y hy) i j
  have S := actualGraph_normalized_coefficient_retains_scaled_Holder_price A' P L z r α C M 2
    hr.le hα.le hC hM p U (fun x hx y hy i j=>C' x y hx hy i j)
  change (∀ x∈closedBall (0:SpaceModel) 2,0≤(2:ℝ)→∀ i j,
    |((1:Matrix Ix3 Ix3 ℝ)-Q' x) i j|≤9*M^2*C*(r*‖L‖)^α*2^α) ∧
    (∀ x∈closedBall (0:SpaceModel) 2,∀ y∈closedBall (0:SpaceModel) 2,∀ i j,
      |(Q' x-Q' y) i j|≤9*M^2*C*(r*‖L‖)^α*‖x-y‖^α) at S
  have NX : 9*M^2*C*(r*‖L‖)^α=V*r^α := by
    rw [Real.mul_rpow hr.le (norm_nonneg _)]
    unfold V
    ring
  rw [NX] at S
  have R' (x : SpaceModel) : Q' x=Q x-P.transpose*A n z*P+1 := by
    change P.transpose*(A n (a x)-A n z+A₀)*P=_
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,unit]
    rfl
  have amp (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) (i j : Ix3) :
      |(1:Matrix Ix3 Ix3 ℝ) i j-Q x i j|≤Z*r^α := by
    have b := S.1 x hx (by norm_num) i j
    rw [R'] at b
    simp only [Matrix.sub_apply,Matrix.add_apply] at b
    rw [show (1:Matrix Ix3 Ix3 ℝ) i j-(Q x i j-(P.transpose*A n z*P) i j+
      (1:Matrix Ix3 Ix3 ℝ) i j)=(P.transpose*A n z*P) i j-Q x i j by ring] at b
    have c := nC i j
    calc
      _≤|(1:Matrix Ix3 Ix3 ℝ) i j-(P.transpose*A n z*P) i j|+
        |(P.transpose*A n z*P) i j-Q x i j| := by
        rw [show (1:Matrix Ix3 Ix3 ℝ) i j-Q x i j=
          ((1:Matrix Ix3 Ix3 ℝ) i j-(P.transpose*A n z*P) i j)+
          ((P.transpose*A n z*P) i j-Q x i j) by ring]
        exact abs_add_le _ _
      _≤r^α+(V*r^α)*2^α := add_le_add c b
      _=_ := by unfold Z; ring
  have osc (x y : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2)
      (hy : y∈closedBall (0:SpaceModel) 2) (i j : Ix3) :
      |((1:Matrix Ix3 Ix3 ℝ) i j-Q x i j)-((1:Matrix Ix3 Ix3 ℝ) i j-Q y i j)|≤
        (V*r^α)*‖x-y‖^α := by
    have H := S.2 x hx y hy i j
    rw [R',R'] at H
    simp only [Matrix.sub_apply,Matrix.add_apply] at H
    rw [show ((1:Matrix Ix3 Ix3 ℝ) i j-Q x i j)-((1:Matrix Ix3 Ix3 ℝ) i j-Q y i j)=
      -(Q x i j-(P.transpose*A n z*P) i j+(1:Matrix Ix3 Ix3 ℝ) i j-
        (Q y i j-(P.transpose*A n z*P) i j+(1:Matrix Ix3 Ix3 ℝ) i j)) by ring,abs_neg]
    exact H
  have F := actualGraph_cutoff_Holder_matrix_local_to_global (closedBall (0:SpaceModel) 2) χ
    (fun x i j=>(1:Matrix Ix3 Ix3 ℝ) i j-Q x i j) α B K (Z*r^α) (V*r^α) hB hK
    (mul_nonneg Z₀ hrα.le) (mul_nonneg V₀ hrα.le) χs χb χh amp (fun x hx y hy i j=>osc x y hx hy i j)
  have T : B*(Z*r^α)+B*(V*r^α)+K*(Z*r^α)=e := by unfold e E; ring
  rw [T] at F
  exact F

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_Schauder_radius_with_uniform_center_errors