import TOD4_SCHAUDER_ACTUAL_SMALL_HEIGHT_TRUE_LINEAR_HOLDER_HESSIAN
import TOD4_SCHAUDER_ACTUAL_DRIFT_TRUE_THIRD_DERIVATIVE_PRICE

/-! The third derivatives of the same small height are linear
in the true height and forcing budget. These are ordinary
Cartesian derivatives before any radius is substituted. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped ContDiff Topology BigOperators
noncomputable section

set_option maxHeartbeats 2200000 in
theorem actualGraph_same_small_height_true_family_third_jets
    (z : SpaceModel) (R α ℓ B D B₁ D₁ : ℝ) (R₀ : 0<R) (R₁ : R≤1)
    (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ) (B₀ : 0≤B) (D₀ : 0≤D)
    (B₁₀ : 0≤B₁) (D₁₀ : 0≤D₁)
    (As : ℕ→SpaceModel→Matrix Ix3 Ix3 ℝ) (bs : ℕ→Ix3→SpaceModel→ℝ)
    (A₀ : Matrix Ix3 Ix3 ℝ)
    (sym₀ : ∀ i j,A₀ i j=A₀ j i)
    (pos₀ : ∀ q : Tangent,q≠0→0<spinPhysicalQuadratic A₀ q)
    (AC : ∀ n i j,ContDiffOn ℝ 1 (fun x=>As n x i j) (ball z R))
    (bC : ∀ n j,ContDiffOn ℝ 1 (bs n j) (ball z R))
    (AH : ∀ n i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>As n x i j))
    (BH : ∀ n j,ActualGraphLocalScalarHolderBound (ball z R) α D (bs n j))
    (dAH : ∀ n i j k,ActualGraphLocalScalarHolderBound (ball z R) α B₁
      (graphDir (endUnitAxis k) (fun x=>As n x i j)))
    (dBH : ∀ n j k,ActualGraphLocalScalarHolderBound (ball z R) α D₁
      (graphDir (endUnitAxis k) (bs n j)))
    (sym : ∀ n x,x∈ball z R→∀ i j,As n x i j=As n x j i)
    (pos : ∀ n x,x∈ball z R→∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (As n x) (fun i=>v i))
    (lim : ∀ i j,Tendsto (fun n=>As n z i j) atTop (𝓝 (A₀ i j))) :
    ∃ ρ>0,∃ C≥1,∀ᶠ n in atTop,
      ∀ (u f : SpaceModel→ℝ) (b : ℝ),0<b→ContDiffOn ℝ ∞ u (ball z (2*R)) →
        (∀ x∈ball z R,|u x|≤b) → ContDiffOn ℝ 1 f (ball z R) →
        ActualGraphLocalScalarHolderBound (ball z R) α b f →
        (∀ k,ActualGraphLocalScalarHolderBound (ball z R) α b (graphDir (endUnitAxis k) f)) →
        EqOn (actualNewtonMatrixContraction (As n) (graphCoreHessian u))
          (actualGraphDriftCorrectedLoad f (bs n) u) (ball z R) →
        ∀ x∈ball z ρ,
          |u x|≤C*b ∧ (∀ i,|graphDir (endUnitAxis i) u x|≤C*b) ∧
          (∀ i j,|graphCoreHessian u x i j|≤C*b) ∧
          ∀ i j k,|graphCoreHessian (graphDir (endUnitAxis k) u) x i j|≤C*b := by
  obtain ⟨r,r₀,rR,L,L₀,J⟩ := actualGraph_same_small_height_convergent_drift_linear_Holder_Hessian
    z R α ℓ B D R₀ R₁ α₀ α₁ ℓ₀ B₀ D₀ As bs A₀ sym₀ pos₀ AH BH sym pos lim
  obtain ⟨K,K₀,H⟩ := actualGraph_true_drift_interior_third_derivatives_from_same_Holder_jets
    α ℓ B D α₀ α₁ ℓ₀ B₀ D₀
  let C₃ := K*(L+1+18*B₁*L+6*D₁*L)/r^2
  have C₃₀ : 0≤C₃ := by dsimp [C₃]; positivity
  let C := 1+L+C₃
  have C₁ : 1≤C := by dsimp [C]; linarith only [L₀,C₃₀]
  have lc : L≤C := by dsimp [C]; linarith only [C₃₀]
  have kc : C₃≤C := by dsimp [C]; linarith only [L₀]
  refine ⟨r/2,half_pos r₀,C,C₁,?_⟩
  filter_upwards [J] with n E
  intro u f b b₀ uc ub fc fH fx law x X
  obtain ⟨G,W⟩ := E u f b b₀ (uc.of_le (by simp)) ub fH law
  have inc : ball z r⊆ball z R := ball_subset_ball (by linarith only [R₀,rR])
  have ins : ball z (r/2)⊆ball z r := ball_subset_ball (half_le_self r₀.le)
  have bu : 0≤L*b := mul_nonneg L₀ b₀.le
  have h := H z r r₀ (by linarith only [rR,R₁,R₀]) (As n) (bs n) u f
    B₁ D₁ (L*b) (L*b) b B₁₀ D₁₀ bu bu b₀.le
    (uc.mono (ball_subset_ball (by linarith only [R₀,rR])))
    (fun i j=>(AC n i j).mono inc) (fun j=>(bC n j).mono inc) (fc.mono inc)
    (fun i j=>actualGraph_local_Holder_mono_domain _ _ inc α B _ (AH n i j))
    (fun j=>actualGraph_local_Holder_mono_domain _ _ inc α D _ (BH n j))
    (fun k i j=>actualGraph_local_Holder_mono_domain _ _ inc α B₁ _ (dAH n i j k))
    (fun k j=>actualGraph_local_Holder_mono_domain _ _ inc α D₁ _ (dBH n j k))
    G W (fun k=>actualGraph_local_Holder_mono_domain _ _ inc α b _ (fx k))
    (fun y Y=>sym n y (inc Y)) (fun y Y=>pos n y (inc Y)) (law.mono inc) x X
  refine ⟨(ub x (inc (ins X))).trans (le_mul_of_one_le_left b₀.le C₁),
    (fun i=>((G i).1 x (ins X)).trans (mul_le_mul_of_nonneg_right lc b₀.le)),
    (fun i j=>((W i j).1 x (ins X)).trans (mul_le_mul_of_nonneg_right lc b₀.le)),?_⟩
  intro i j k
  refine (show |graphCoreHessian (graphDir (endUnitAxis k) u) x i j|≤C₃*b from ?_).trans
    (mul_le_mul_of_nonneg_right kc b₀.le)
  apply (le_of_mul_le_mul_left _ (sq_pos_of_pos r₀))
  calc
    _ ≤ K*(L*b+(b+18*B₁*(L*b)+6*D₁*(L*b))) := h i j k
    _ = r^2*(C₃*b) := by
      dsimp only [C₃]
      field_simp [r₀.ne']
      ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_small_height_true_family_third_jets