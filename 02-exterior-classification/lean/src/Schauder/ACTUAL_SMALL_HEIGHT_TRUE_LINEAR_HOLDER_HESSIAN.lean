import TOD4_SCHAUDER_ACTUAL_SMALL_HEIGHT_TRUE_LOWER_PRICES_R2
import TOD4_SCHAUDER_ACTUAL_CLASSICAL_C2_NATIVE_H2_INPUT
import TOD4_SCHAUDER_ACTUAL_CONVERGENT_LINEAR_HOLDER_HESSIAN

/-! Real interior C^{2,α} small-height price on a uniformly
buffered family. The data are the height and the true forcing;
the estimates do not depend on the Hessian of the input family. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped ContDiff Topology BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 2200000 in
theorem actualGraph_same_small_height_convergent_drift_linear_Holder_Hessian
    (z : SpaceModel) (R α ℓ B D : ℝ) (R₀ : 0<R) (R₁ : R≤1)
    (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ) (B₀ : 0≤B) (D₀ : 0≤D)
    (As : ℕ→SpaceModel→Matrix Ix3 Ix3 ℝ) (bs : ℕ→Ix3→SpaceModel→ℝ)
    (A₀ : Matrix Ix3 Ix3 ℝ)
    (sym₀ : ∀ i j,A₀ i j=A₀ j i)
    (pos₀ : ∀ q : Tangent,q≠0→0<spinPhysicalQuadratic A₀ q)
    (AH : ∀ n i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>As n x i j))
    (BH : ∀ n j,ActualGraphLocalScalarHolderBound (ball z R) α D (bs n j))
    (sym : ∀ n x,x∈ball z R→∀ i j,As n x i j=As n x j i)
    (pos : ∀ n x,x∈ball z R→∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (As n x) (fun i=>v i))
    (lim : ∀ i j,Tendsto (fun n=>As n z i j) atTop (𝓝 (A₀ i j))) :
    ∃ ρ>0,ρ≤R/8 ∧ ∃ C≥0,∀ᶠ n in atTop,
      ∀ (u f : SpaceModel→ℝ) (b : ℝ),0<b→ContDiffOn ℝ 2 u (ball z (2*R)) →
        (∀ x∈ball z R,|u x|≤b) → ActualGraphLocalScalarHolderBound (ball z R) α b f →
        EqOn (actualNewtonMatrixContraction (As n) (graphCoreHessian u))
          (actualGraphDriftCorrectedLoad f (bs n) u) (ball z R) →
        (∀ i,ActualGraphLocalScalarHolderBound (ball z ρ) α (C*b) (graphDir (endUnitAxis i) u)) ∧
        (∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α (C*b) (fun x=>graphCoreHessian u x i j)) := by
  obtain ⟨V,V₀,H,H₀,L,L₀,lower⟩ := actualGraph_true_small_height_lower_Holder_prices_with_drift
    α ℓ B D R α₀ α₁ ℓ₀ B₀ D₀ R₀ R₁
  let r := R/8
  have r₀ : 0<r := by dsimp [r]; positivity
  have rR : r<R := by dsimp [r]; linarith only [R₀]
  have inc : closedBall z r⊆ball z R := closedBall_subset_ball rR
  have ib : ball z r⊆ball z R := ball_subset_ball rR.le
  obtain ⟨s,s₀,P,P₀,price⟩ := actualGraph_true_convergent_operators_linear_Holder_Hessian z r α B r₀ α₀ α₁
    As A₀ sym₀ pos₀ (fun n x X=>sym n x (ib X))
    (fun n i j=>actualGraph_local_Holder_mono_domain _ _ inc α B _ (AH n i j)) lim
  let ρ := min s r
  let M := 2*(1+V+H+L)
  have M₀ : 0<M := by dsimp [M]; positivity
  let C := 2*V+P*M
  have C₀ : 0≤C := by dsimp [C]; positivity
  refine ⟨ρ,lt_min s₀ r₀,min_le_right _ _,C,C₀,?_⟩
  filter_upwards [price] with n E
  intro u f b b₀ uc U F law
  let v := fun j : Ix3=>graphDir (endUnitAxis j) u
  let w := fun i j : Ix3=>fun x=>graphCoreHessian u x i j
  let f' := actualGraphDriftCorrectedLoad f (bs n) u
  obtain ⟨vb,ub,fb⟩ := lower z u f (As n) (bs n) b b b₀.le b₀.le uc U F
    (AH n) (BH n) (sym n) (pos n) law
  have same (X : ℝ) (X₀ : 0≤X) (Xm : 2*X≤M)
      (g : SpaceModel→ℝ) (gH : ActualGraphLocalScalarHolderBound (closedBall z r) α (X*(b+b)) g) :
      ActualGraphLocalScalarHolderBound (closedBall z r) α (M*b) g := by
    apply actualGraph_Holder_local_mono_constant _ α (X*(b+b)) (M*b) _ _ gH
    nlinarith only [mul_le_mul_of_nonneg_right Xm b₀.le,X₀]
  have uH := same H H₀ (by dsimp [M];linarith only [V₀,L₀]) u ub
  have sH := same L L₀ (by dsimp [M];linarith only [V₀,H₀]) f' fb
  have vH (j : Ix3) := same V V₀ (by dsimp [M];linarith only [H₀,L₀]) (v j) (vb j)
  obtain ⟨ui,vi,wi,du,dv⟩ := actualGraph_classical_C2_supplies_same_local_L2_and_weak_jets z r (2*R)
    (by dsimp [r];linarith only [R₀]) u uc
  have ae : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z r),
      actualNewtonMatrixContraction (As n) (fun x i j=>w i j x) x=f' x :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono (fun _ X=>law (ib X))
  have E' := E u f' v w (M*b) (mul_pos M₀ b₀) uH sH vH ui vi wi du dv ae
  have inc' : ball z ρ⊆closedBall z r := (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have ins : ball z ρ⊆ball z s := ball_subset_ball (min_le_left _ _)
  constructor
  · intro i
    have g := actualGraph_local_Holder_mono_domain _ _ inc' α (V*(b+b)) (v i) (vb i)
    refine actualGraph_Holder_local_mono_constant _ α _ _ ?_ _ g
    dsimp only [C]
    nlinarith only [mul_nonneg P₀ (mul_nonneg M₀.le b₀.le)]
  · intro i j
    have g := actualGraph_local_Holder_mono_domain _ _ ins α (P*(M*b)) _ (E'.2 i j)
    refine actualGraph_Holder_local_mono_constant _ α _ _ ?_ _ g
    dsimp only [C]
    nlinarith only [mul_nonneg V₀ b₀.le]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_small_height_convergent_drift_linear_Holder_Hessian