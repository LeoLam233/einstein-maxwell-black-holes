import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_R2
import TOD4_SCHAUDER_ACTUAL_DRIFT_PHYSICAL_UNIFORM_HESSIAN
import TOD4_GRAPH_ACTUAL_FILLING_GLOBAL_HEIGHT_L2_ABSORB_R2

/-! Before the actual scalar solution is supplied, select a
single small written ball on which every such solution oscillates
by at most half its sup-plus-load price. The same physical ball
will supply a nonzero fixed volume for L² absorption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1300000 in
theorem actualFilling_choose_fixed_local_height_oscillation_ball
    (α ℓ B D : ℝ) (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ) (B₀ : 0≤B) (D₀ : 0≤D)
    (z : SpaceModel) (R : ℝ) (R₀ : 0<R) (R₁ : R≤1)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
    (aH : ∀ i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>A x i j))
    (bH : ∀ i,ActualGraphLocalScalarHolderBound (ball z R) α D (b i))
    (sym : ∀ x∈ball z R,∀ i j,A x i j=A x j i)
    (ell : ∀ x∈ball z R,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) :
    ∃ s>0,s≤R/8 ∧ ∀ (u f : SpaceModel→ℝ) (U S : ℝ),0≤U→0≤S→
      ContDiffOn ℝ 2 u (ball z (2*R)) →
      (∀ x∈ball z R,|u x|≤U) →
      ActualGraphLocalScalarHolderBound (ball z R) α S f →
      (∀ x∈ball z R,actualNewtonMatrixContraction A (graphCoreHessian u) x=
        actualGraphDriftCorrectedLoad f b u x) →
      ∀ x∈closedBall z s,∀ y∈closedBall z s,|u x-u y|≤(U+S)/2 := by
  obtain ⟨C,C₀,Hess⟩ := actualGraph_true_interior_uniform_Hessian_with_drift α ℓ B D α₀ α₁ ℓ₀ B₀ D₀
  let M := 3*(8/R+3*C/(4*R))
  have M₀ : 0≤M := by dsimp [M]; positivity
  let s := min (R/8) (1/(4*(M+1)))
  have s₀ : 0<s := lt_min (by positivity) (by positivity)
  have sR : s≤R/8 := min_le_left _ _
  have sM : (2*s)*M≤1/2 := by
    have h : s≤1/(4*(M+1)) := min_le_right _ _
    have n : 0<4*(M+1) := by positivity
    have p := (le_div_iff₀ n).mp h
    nlinarith only [p,s₀]
  refine ⟨s,s₀,sR,?_⟩
  intro u f U S U₀ S₀ uC uH fH eq x hx y hy
  let K := C*(U+S)/R^2
  have K₀ : 0≤K := by dsimp [K]; positivity
  have OC : ContDiffOn ℝ 2 u (ball z (R/2)) :=
    uC.mono (ball_subset_ball (by linarith only [R₀]))
  have KH (v : SpaceModel) (hv : v∈ball z (R/2)) (i j : Ix3) :
      |graphCoreHessian u v i j|≤K := by
    apply (le_div_iff₀ (sq_pos_of_pos R₀)).mpr
    rw [mul_comm]
    exact Hess z R R₀ R₁ u f A b U S U₀ S₀ uC uH fH aH bH sym ell eq v hv i j
  have U' (v : SpaceModel) (hv : v∈ball z (R/2)) : |u v|≤U :=
    uH v (ball_subset_ball (by linarith only [R₀]) hv)
  have slope (v : SpaceModel) (hv : v∈closedBall z s) (j : Ix3) :
      |graphDir (endUnitAxis j) u v|≤(8/R+3*C/(4*R))*(U+S) := by
    have L := actualGraph_slope_increment_price_from_original_sup z s (R/2) (R/4) U K
      (by positivity) (by linarith only [sR,R₀]) u OC K₀ U' KH v hv j
    have E : 2*U/(R/4)+3*K*(R/4)=(8/R)*U+(3*C/(4*R))*(U+S) := by
      dsimp [K]
      field_simp
      ring
    rw [E] at L
    calc
      _ ≤ _ := L
      _ ≤ (8/R)*(U+S)+(3*C/(4*R))*(U+S) := by
        gcongr
        linarith only [S₀]
      _ = _ := by ring
  have sO : closedBall z s⊆ball z (R/2) :=
    closedBall_subset_ball (by linarith only [sR,R₀])
  have dAt (v : SpaceModel) (hv : v∈closedBall z s) : DifferentiableAt ℝ u v :=
    (OC.contDiffAt (isOpen_ball.mem_nhds (sO hv))).differentiableAt (by norm_num)
  have Nd (v : SpaceModel) (hv : v∈closedBall z s) : ‖fderiv ℝ u v‖≤M*(U+S) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg M₀ (add_nonneg U₀ S₀))
    intro a
    conv_lhs => rw [←sum_smul_endUnitAxis a,map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Ix3,‖a‖*((8/R+3*C/(4*R))*(U+S)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a j)
          (slope v hv j) (abs_nonneg _) (norm_nonneg _)
      _ = M*(U+S)*‖a‖ := by simp [M]; ring
  have DD : ‖x-y‖≤2*s := by
    rw [←dist_eq_norm]
    exact (dist_triangle_right x y z).trans (by
      have l := mem_closedBall.mp hx
      have r := mem_closedBall.mp hy
      linarith only [l,r])
  rw [←Real.norm_eq_abs]
  calc
    _ ≤ M*(U+S)*‖x-y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le dAt Nd (convex_closedBall _ _) hy hx
    _ ≤ M*(U+S)*(2*s) := mul_le_mul_of_nonneg_left DD (by positivity)
    _ = ((2*s)*M)*(U+S) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right sM (add_nonneg U₀ S₀)
      linarith only [h]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_choose_fixed_local_height_oscillation_ball