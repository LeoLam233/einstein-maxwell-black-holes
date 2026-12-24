import TOD4_SCHAUDER_ACTUAL_COMMON_RELATIVE_CENTER_R6
import TOD4_SCHAUDER_ACTUAL_WEIGHTED_HESSIAN_ABSORB_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! A genuine C² original solution on the outer buffered ball has
an interior Hessian bound independent of its own outer Hessian.
The compactness bound used during absorption is purely individual. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphFullHessianSize (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,|graphCoreHessian u x i j|

theorem actualGraph_fullHessian_size_bounds_slot (u : SpaceModel→ℝ) (x : SpaceModel)
    (i j : Ix3) : |graphCoreHessian u x i j|≤actualGraphFullHessianSize u x := by
  unfold actualGraphFullHessianSize
  calc
    _ ≤ ∑ k : Ix3,|graphCoreHessian u x i k| :=
      Finset.single_le_sum (fun k _=>abs_nonneg (graphCoreHessian u x i k)) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum
      (fun l _=>Finset.sum_nonneg (fun k _=>abs_nonneg (graphCoreHessian u x l k))) (Finset.mem_univ i)

set_option maxHeartbeats 1900000 in
theorem actualGraph_true_interior_uniform_Hessian
    (α ℓ B : ℝ) (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ) (B₀ : 0≤B) :
    ∃ C≥0,∀ (z : SpaceModel) (R : ℝ),0<R→R≤1→
      ∀ (u f : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
      (U S : ℝ),0≤U→0≤S→
      ContDiffOn ℝ 2 u (ball z (2*R)) →
      (∀ x∈ball z R,|u x|≤U) →
      ActualGraphLocalScalarHolderBound (ball z R) α S f →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>A x i j)) →
      (∀ x∈ball z R,∀ i j,A x i j=A x j i) →
      (∀ x∈ball z R,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) →
      (∀ x∈ball z R,actualNewtonMatrixContraction A (graphCoreHessian u) x=f x) →
      ∀ x∈ball z (R/2),∀ i j,R^2*|graphCoreHessian u x i j|≤C*(U+S) := by
  let δ : ℝ := 1/100
  have δ₀ : 0<δ := by norm_num [δ]
  obtain ⟨ε,ε₀,C,C₀,center⟩ :=
    actualGraph_common_relative_center_estimates α ℓ B δ α₀ α₁ ℓ₀ B₀ δ₀
  let Δ := 9*δ
  have q : 0<1-4*Δ := by norm_num [Δ,δ]
  let C' := 4*(9*C)/((1-4*Δ)*ε^2)
  have C'₀ : 0≤C' := by dsimp [C']; positivity
  refine ⟨C',C'₀,?_⟩
  intro z R R₀ R₁ u f A U S U₀ S₀ uc uh fH aH sym E eq x hx i j
  let H := actualGraphFullHessianSize u
  have h₀ (y : SpaceModel) (_hy : y∈ball z R) : 0≤H y :=
    Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
  have hContinuous (k l : Ix3) : ContinuousOn (fun y=>graphCoreHessian u y k l) (ball z (2*R)) := by
    have e : ((1:WithTop ENat)+1)=2 := by norm_num
    have h₁ := actualGraph_axis_derivative_local_regular (ball z (2*R)) isOpen_ball l u 1 (by rw [e]; exact uc)
    have h₂ := actualGraph_axis_derivative_local_regular (ball z (2*R)) isOpen_ball k
      (actualGraphAxisDerivative l u) 0 (by simpa using h₁)
    exact h₂.continuousOn
  have hContinuous' : ContinuousOn H (closedBall z R) := by
    have q : closedBall z R⊆ball z (2*R) := closedBall_subset_ball (by linarith only [R₀])
    refine continuousOn_finsetSum _ (fun k _=> continuousOn_finsetSum _ ?_)
    exact fun l _=>((hContinuous k l).mono q).abs
  obtain ⟨M,hM⟩ := (isCompact_closedBall z R).bddAbove_image hContinuous'
  have HB : ∃ M≥0,∀ y∈ball z R,H y≤M :=
    ⟨max M 0,le_max_right _ _,fun y hy=>(hM (mem_image_of_mem H (ball_subset_closedBall hy))).trans (le_max_left _ _)⟩
  have loc (y : SpaceModel) (hy : y∈ball z R) (m : ℝ) (m₀ : 0≤m)
      (hm : ∀ z'∈ball y ((R-dist y z)/2),H z'≤m) :
      (ε*(R-dist y z))^2*H y≤9*C*(U+S)+Δ*(ε*(R-dist y z))^2*m := by
    let d := R-dist y z
    have d₀ : 0<d := sub_pos.mpr (mem_ball.mp hy)
    have d₁ : d≤1 := (sub_le_self _ dist_nonneg).trans R₁
    have yf : ball y (d/2)⊆ball z R := fun w hw=>
      (actualGraph_distance_to_ball_boundary_comparable z y w R hy hw).1
    have y2 : ball y (d/2)⊆ball z (2*R) := yf.trans (ball_subset_ball (by linarith only [R₀]))
    have k (l n : Ix3) := center y d d₀ d₁ u f A U S m U₀ S₀ m₀ (uc.mono y2)
      (fun w hw=>uh w (yf hw))
      (fun w hw l n=>(actualGraph_fullHessian_size_bounds_slot u w l n).trans (hm w hw))
      (actualGraph_local_Holder_mono_domain _ _ yf α S f fH)
      (fun l n=>actualGraph_local_Holder_mono_domain _ _ yf α B _ (aH l n))
      (fun w hw=>sym w (yf hw)) (E y hy) (fun w hw=>eq w (yf hw)) l n
    unfold H actualGraphFullHessianSize
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Ix3,∑ _ : Ix3,(C*(U+S)+δ*(ε*d)^2*m) :=
        Finset.sum_le_sum (fun l _=>Finset.sum_le_sum (fun n _=>k l n))
      _ = _ := by simp [Fintype.card_fin,Δ,d]; ring
  have xR : x∈ball z R := ball_subset_ball (by linarith only [R₀]) hx
  have b := actualGraph_interior_weighted_hessian_absorption z R ε Δ (9*C*(U+S))
    R₀ ε₀ (by positivity) (by norm_num [Δ,δ]) H h₀ HB loc x xR
  have d : 0<R-dist x z := sub_pos.mpr (mem_ball.mp xR)
  have D : R≤2*(R-dist x z) := by linarith only [mem_ball.mp hx]
  have D' : R^2≤4*(R-dist x z)^2 := by
    have c := pow_le_pow_left₀ R₀.le D 2
    nlinarith only [c]
  have Z := (actualGraph_fullHessian_size_bounds_slot u x i j)
  have Q : ε^2*(R^2*|graphCoreHessian u x i j|)≤4*(ε*(R-dist x z))^2*H x := by
    calc
      _ ≤ ε^2*(4*(R-dist x z)^2*H x) := mul_le_mul_of_nonneg_left
        (mul_le_mul D' Z (abs_nonneg _) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  apply (le_of_mul_le_mul_left _ (sq_pos_of_pos ε₀))
  calc
    ε^2*(R^2*|graphCoreHessian u x i j|) ≤ 4*(ε*(R-dist x z))^2*H x := Q
    _ ≤ 4*((9*C*(U+S))/(1-4*Δ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b (by norm_num)
    _ = ε^2*(C'*(U+S)) := by
      dsimp only [C']
      field_simp [q.ne',ε₀.ne']

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_fullHessian_size_bounds_slot
#print axioms EMClassification.Tod4.actualGraph_true_interior_uniform_Hessian
