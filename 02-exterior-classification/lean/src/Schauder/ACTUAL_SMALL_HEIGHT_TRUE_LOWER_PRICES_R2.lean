import TOD4_SCHAUDER_ACTUAL_DRIFT_PHYSICAL_UNIFORM_HESSIAN
import TOD4_SCHAUDER_ACTUAL_SMOOTH_BUFFERED_LOWER_PRICES_R2

/-! The gradient Holder data used by the small-height argument
grow linearly with the actual sup-height and forcing. The outer
Hessian of each member is not part of the price. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actualGraph_true_small_height_lower_Holder_prices_with_drift
    (α ℓ B D R : ℝ) (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ)
    (B₀ : 0≤B) (D₀ : 0≤D) (R₀ : 0<R) (R₁ : R≤1) :
    ∃ V≥0,∃ H≥0,∃ L≥0,∀ (z : SpaceModel) (u f : SpaceModel→ℝ)
      (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
      (U S : ℝ),0≤U→0≤S→ContDiffOn ℝ 2 u (ball z (2*R)) →
      (∀ x∈ball z R,|u x|≤U) →
      ActualGraphLocalScalarHolderBound (ball z R) α S f →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>A x i j)) →
      (∀ i,ActualGraphLocalScalarHolderBound (ball z R) α D (b i)) →
      (∀ x∈ball z R,∀ i j,A x i j=A x j i) →
      (∀ x∈ball z R,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) →
      EqOn (actualNewtonMatrixContraction A (graphCoreHessian u))
        (actualGraphDriftCorrectedLoad f b u) (ball z R) →
      (∀ i,ActualGraphLocalScalarHolderBound (closedBall z (R/8)) α (V*(U+S)) (graphDir (endUnitAxis i) u)) ∧
      ActualGraphLocalScalarHolderBound (closedBall z (R/8)) α (H*(U+S)) u ∧
      ActualGraphLocalScalarHolderBound (closedBall z (R/8)) α (L*(U+S)) (actualGraphDriftCorrectedLoad f b u) := by
  obtain ⟨C,C₀,HE⟩ := actualGraph_true_interior_uniform_Hessian_with_drift α ℓ B D α₀ α₁ ℓ₀ B₀ D₀
  let t := R/8
  let k := C/R^2
  let V := 4/(t*t^α)+6*k*t^(1-α)
  have t₀ : 0<t := by dsimp [t]; positivity
  have t₁ : t≤1 := by dsimp [t]; linarith only [R₁]
  have k₀ : 0≤k := by dsimp [k]; positivity
  have V₀ : 0≤V := by dsimp [V]; positivity
  refine ⟨V,V₀,2+3*V,by positivity,1+6*D*V,by positivity,?_⟩
  intro z u f A b U S U₀ S₀ uc uh fH aH bH sy po E
  let N := U+S
  let K := k*N
  have N₀ : 0≤N := add_nonneg U₀ S₀
  have K₀ : 0≤K := mul_nonneg k₀ N₀
  have HH (x : SpaceModel) (X : x∈ball z (R/2)) (i j : Ix3) :
      |graphCoreHessian u x i j|≤K := by
    have h := HE z R R₀ R₁ u f A b U S U₀ S₀ uc uh fH aH bH sy po (fun _ X=>E X) x X i j
    have p : 0<R^2 := sq_pos_of_pos R₀
    apply (le_of_mul_le_mul_left _ p)
    have e : R^2*K=C*(U+S) := by dsimp [K,k,N]; field_simp [R₀.ne']
    rwa [e]
  have slope (i : Ix3) : ActualGraphLocalScalarHolderBound (closedBall z (R/4)) α (V*N)
      (graphDir (endUnitAxis i) u) := by
    have S' := actualGraph_classical_slope_full_holder_from_original_sup z (R/4) (R/2) t α N K t₀ t₁
      (by dsimp [t];linarith only [R₀]) α₀ α₁.le N₀ K₀ u
      (uc.mono (ball_subset_ball (by linarith only [R₀])))
      (fun x X=>(uh x (ball_subset_ball (by linarith only [R₀]) X)).trans (le_add_of_nonneg_right S₀))
      HH i
    convert S' using 1
    dsimp only [V,K]
    ring
  have inc : closedBall z (R/8)⊆closedBall z (R/4) := closedBall_subset_closedBall (by linarith only [R₀])
  let O := actualGraphAffineBall z (R/4)
  have oi : closedBall z (R/8)⊆(O : Set SpaceModel) := closedBall_subset_ball (by linarith only [R₀])
  have ou : (O : Set SpaceModel)⊆ball z R := ball_subset_ball (by linarith only [R₀])
  have cu : closedBall z (R/8)⊆ball z R := oi.trans ou
  have hU := actualGraph_Holder_from_native_slope_bound_and_height O (convex_ball _ _) u
    ((uc.of_le (by norm_num : (1:WithTop ENat)≤2)).mono (ou.trans (ball_subset_ball (by linarith only [R₀]))))
    α N (V*N) α₀ α₁.le N₀ (mul_nonneg V₀ N₀)
    (fun x X=>(uh x (ou X)).trans (le_add_of_nonneg_right S₀))
    (fun x X i=>(slope i).1 x (ball_subset_closedBall X))
  have hV (i : Ix3) := actualGraph_local_Holder_mono_domain _ _ inc α (V*N) _ (slope i)
  have f' := actualGraph_local_Holder_mono_domain _ _ cu α S f fH
  have b' (i : Ix3) := actualGraph_local_Holder_mono_domain _ _ cu α D (b i) (bH i)
  have src := actualGraph_actual_drift_source_Holder (closedBall z (R/8)) α S D (V*N)
    D₀ (mul_nonneg V₀ N₀) f b u f' b' hV
  refine ⟨hV,?_,?_⟩
  · have h := actualGraph_local_Holder_mono_domain _ _ oi α (2*N+3*(V*N)) u hU
    convert h using 1
    ring
  · refine actualGraph_Holder_local_mono_constant _ α (S+6*D*(V*N)) ((1+6*D*V)*N) ?_ _ src
    dsimp only [N]
    nlinarith only [U₀]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_small_height_lower_Holder_prices_with_drift