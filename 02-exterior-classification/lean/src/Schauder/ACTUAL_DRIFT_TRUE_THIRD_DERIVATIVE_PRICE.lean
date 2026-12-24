import TOD4_SCHAUDER_ACTUAL_NONDIVERGENCE_DRIFT_DIFFERENTIATE_R2
import TOD4_SCHAUDER_ACTUAL_DRIFT_PHYSICAL_UNIFORM_HESSIAN

/-! The first differentiated equation still uses the same
actual elliptic matrix and drift. The extra finite sums cost
only first coefficient Hölder norms times the already paid
gradient/Hessian Hölder norms of that same height. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_differentiated_drift_load_Holder_price
    (O : Set SpaceModel) (α A₁ B₁ V W S : ℝ)
    (a₀ : 0≤A₁) (b₀ : 0≤B₁) (v₀ : 0≤V) (w₀ : 0≤W)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ) (u f : SpaceModel→ℝ) (k : Ix3)
    (A' : ∀ i j,ActualGraphLocalScalarHolderBound O α A₁ (graphDir (endUnitAxis k) (fun y=>A y i j)))
    (B' : ∀ j,ActualGraphLocalScalarHolderBound O α B₁ (graphDir (endUnitAxis k) (b j)))
    (v : ∀ i,ActualGraphLocalScalarHolderBound O α V (graphDir (endUnitAxis i) u))
    (w : ∀ i j,ActualGraphLocalScalarHolderBound O α W (fun x=>graphCoreHessian u x i j))
    (F : ActualGraphLocalScalarHolderBound O α S (graphDir (endUnitAxis k) f)) :
    ActualGraphLocalScalarHolderBound O α (S+18*A₁*W+6*B₁*V)
      (actualGraphSameDerivativeLoad A b u f k) := by
  let E := fun (i j : Ix3) x=>graphDir (endUnitAxis k) (fun y=>A y i j) x*graphCoreHessian u x i j
  let H := fun (j : Ix3) x=>graphDir (endUnitAxis k) (b j) x*graphDir (endUnitAxis j) u x
  have er (i : Ix3) := actualGraph_Holder_local_scalar_sum O α (Finset.univ : Finset Ix3)
    (fun _=>2*A₁*W) (E i) (fun j _=>
      actualGraph_local_scalar_Holder_product O α A₁ W a₀ w₀ _ _ (A' i j) (w i j))
  have e := actualGraph_Holder_local_scalar_sum O α (Finset.univ : Finset Ix3)
    (fun _=>∑ _ : Ix3,2*A₁*W) (fun i x=>∑ j : Ix3,E i j x) (fun i _=>er i)
  have h := actualGraph_Holder_local_scalar_sum O α (Finset.univ : Finset Ix3)
    (fun _=>2*B₁*V) H (fun j _=>
      actualGraph_local_scalar_Holder_product O α B₁ V b₀ v₀ _ _ (B' j) (v j))
  have E' : ActualGraphLocalScalarHolderBound O α (18*A₁*W) (fun x=>∑ i : Ix3,∑ j : Ix3,E i j x) := by
    convert e using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have H' : ActualGraphLocalScalarHolderBound O α (6*B₁*V) (fun x=>∑ j : Ix3,H j x) := by
    convert h using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  let Q := fun x=>∑ i : Ix3,∑ j : Ix3,E i j x
  let T := fun x=>∑ j : Ix3,H j x
  refine ⟨?_,?_⟩
  · intro x X
    change |graphDir (endUnitAxis k) f x-Q x-T x|≤_
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (F.1 x X) (E'.1 x X))) (H'.1 x X))
  · intro x X y Y
    let p := graphDir (endUnitAxis k) f
    change |(p x-Q x-T x)-(p y-Q y-T y)|≤_
    rw [show (p x-Q x-T x)-(p y-Q y-T y)=(p x-p y-(Q x-Q y))-(T x-T y) by ring,
      add_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (F.2 x X y Y) (E'.2 x X y Y))) (H'.2 x X y Y))

theorem actualGraph_true_drift_interior_third_derivatives_from_same_Holder_jets
    (α ℓ A₀ B₀ : ℝ) (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ)
    (a₀ : 0≤A₀) (b₀ : 0≤B₀) :
    ∃ C≥0,∀ (z : SpaceModel) (R : ℝ),0<R→R≤1→
      ∀ (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ) (u f : SpaceModel→ℝ)
      (A₁ B₁ V W S : ℝ),0≤A₁→0≤B₁→0≤V→0≤W→0≤S→
      ContDiffOn ℝ ∞ u (ball z (2*R)) →
      (∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) (ball z R)) →
      (∀ i,ContDiffOn ℝ 1 (b i) (ball z R)) → ContDiffOn ℝ 1 f (ball z R) →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball z R) α A₀ (fun x=>A x i j)) →
      (∀ i,ActualGraphLocalScalarHolderBound (ball z R) α B₀ (b i)) →
      (∀ k i j,ActualGraphLocalScalarHolderBound (ball z R) α A₁ (graphDir (endUnitAxis k) (fun y=>A y i j))) →
      (∀ k i,ActualGraphLocalScalarHolderBound (ball z R) α B₁ (graphDir (endUnitAxis k) (b i))) →
      (∀ i,ActualGraphLocalScalarHolderBound (ball z R) α V (graphDir (endUnitAxis i) u)) →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball z R) α W (fun x=>graphCoreHessian u x i j)) →
      (∀ k,ActualGraphLocalScalarHolderBound (ball z R) α S (graphDir (endUnitAxis k) f)) →
      (∀ x∈ball z R,∀ i j,A x i j=A x j i) →
      (∀ x∈ball z R,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) →
      EqOn (actualNewtonMatrixContraction A (graphCoreHessian u)) (actualGraphDriftCorrectedLoad f b u) (ball z R) →
      ∀ x∈ball z (R/2),∀ i j k,R^2*|graphCoreHessian (graphDir (endUnitAxis k) u) x i j|≤
        C*(V+(S+18*A₁*W+6*B₁*V)) := by
  obtain ⟨C,C₀,E⟩ := actualGraph_true_interior_uniform_Hessian_with_drift α ℓ A₀ B₀ α₀ α₁ ℓ₀ a₀ b₀
  refine ⟨C,C₀,?_⟩
  intro z R R₀ R₁ A b u f A₁ B₁ V W S A₁₀ B₁₀ V₀ W₀ S₀ uc ac bc fc ah bh ax bx vv ww ff sym pos eq x X i j k
  have derC : ContDiffOn ℝ 2 (graphDir (endUnitAxis k) u) (ball z (2*R)) :=
    ((uc.of_le (show (2:WithTop ENat)+1≤∞ by simp)).fderiv_of_isOpen isOpen_ball (by rfl)).clm_apply contDiffOn_const
  have eq' := actualGraph_same_written_drift_equation_differentiates (ball z R) isOpen_ball A b u f k
    (uc.mono (ball_subset_ball (by linarith only [R₀]))) ac bc fc eq
  have H := actualGraph_same_differentiated_drift_load_Holder_price (ball z R) α A₁ B₁ V W S
    A₁₀ B₁₀ V₀ W₀ A b u f k (ax k) (bx k) vv ww (ff k)
  exact E z R R₀ R₁ _ _ A b V (S+18*A₁*W+6*B₁*V) V₀ (by positivity) derC (vv k).1 H
    ah bh sym pos (fun _ Y=>eq' Y) x X i j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_differentiated_drift_load_Holder_price
#print axioms EMClassification.Tod4.actualGraph_true_drift_interior_third_derivatives_from_same_Holder_jets
