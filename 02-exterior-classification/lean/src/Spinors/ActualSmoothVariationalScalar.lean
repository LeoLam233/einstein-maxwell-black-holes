import integration_tod3.SpinActualSmoothForcedScalar

/-! Same weak H¹ variational solution becomes the actual
second-test divergence equation before applying the genuine
scalar all-order regularity theorem. No elliptic inversion or
replacement of the physical scalar occurs at this interface. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff ENNReal BigOperators
noncomputable section

def actualCubeDivergenceVariationalDensity
    (A : Fin 3→Fin 3→CubePoint→ℝ) (G : Fin 3→CubePoint→ℝ) (p : CubePoint→ℝ)
    (x : CubePoint) : ℝ :=
  ∑ i : Fin 3,∑ j : Fin 3,(A i j x*chartDirectional (cubeCoordinate j) p x)*G i x

theorem actual_cube_variational_scalar_gives_same_second_test
    (Ω : Opens CubePoint) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (u f : CubePoint→ℝ) (G : Fin 3→CubePoint→ℝ)
    (u₁ : LocallyIntegrableOn u Ω cubeLebesgue)
    (g₁ : ∀ i,LocallyIntegrableOn (G i) Ω cubeLebesgue)
    (D : ∀ i,TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate i) u (G i))
    (var : ∀ p,SmoothLocalTest Ω p →
      (∫ x,actualCubeDivergenceVariationalDensity A G p x ∂cubeLebesgue)=
        -(∫ x,p x*f x ∂cubeLebesgue)) :
    weakChartDivergenceEquation cubeLebesgue Ω A u f (fun _ _=>0) := by
  intro p hp
  let B := fun i j y=>A i j y*chartDirectional (cubeCoordinate j) p y
  let P := fun i j y=>chartDirectional (cubeCoordinate i) (B i j) y*u y
  let Q := fun i j y=>B i j y*G i y
  have BT (i j : Fin 3) : SmoothLocalTest Ω (B i j) :=
    (hp.directional (cubeCoordinate j)).mul_left (hA i j)
  have IP (i j : Fin 3) : Integrable (P i j) cubeLebesgue :=
    ((BT i j).directional (cubeCoordinate i)).integrable_mul u₁
  have IQ (i j : Fin 3) : Integrable (Q i j) cubeLebesgue := (BT i j).integrable_mul (g₁ i)
  have I (i j : Fin 3) : (∫ x,P i j x ∂cubeLebesgue)= -(∫ x,Q i j x ∂cubeLebesgue) := by
    have H := D i (B i j) (BT i j)
    change (∫ x,Q i j x ∂cubeLebesgue)= -(∫ x,P i j x ∂cubeLebesgue) at H
    rw [H,neg_neg]
  have p1 : (fun y=>chartDivergenceScalar A p y*u y)=fun y=>∑ i,∑ j,P i j y := by
    funext y
    unfold chartDivergenceScalar
    simp only [Finset.sum_mul,P,B]
  have p2 : (fun y=>firstOrderTestLoad f (fun _ _=>0) p y)=fun y=>p y*f y := by
    funext y
    simp only [firstOrderTestLoad,mul_zero,Finset.sum_const_zero,add_zero]
  rw [p1,p2]
  have PS : (∫ y,∑ i,∑ j,P i j y ∂cubeLebesgue)=∑ i : Fin 3,∑ j : Fin 3,∫ y,P i j y ∂cubeLebesgue := by
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>IP i j))]
    exact Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun j _=>IP i j))
  have QS : (∫ y,∑ i,∑ j,Q i j y ∂cubeLebesgue)=∑ i : Fin 3,∑ j : Fin 3,∫ y,Q i j y ∂cubeLebesgue := by
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>IQ i j))]
    exact Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun j _=>IQ i j))
  rw [PS]
  simp only [I,Finset.sum_neg_distrib]
  rw [←QS]
  have V := var p hp
  change (∫ y,∑ i,∑ j,Q i j y ∂cubeLebesgue)= -(∫ y,p y*f y ∂cubeLebesgue) at V
  rw [V,neg_neg]

theorem actual_smooth_forced_scalar_same_variational_solution
    (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sym : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ0 : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (u f : CubePoint→ℝ) (G : Fin 3→CubePoint→ℝ)
    (u2 : MemLp u 2 (cubeLebesgue.restrict Ω)) (fS : ContDiff ℝ ∞ f)
    (u₁ : LocallyIntegrableOn u Ω cubeLebesgue)
    (g₁ : ∀ i,LocallyIntegrableOn (G i) Ω cubeLebesgue)
    (D : ∀ i,TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate i) u (G i))
    (var : ∀ p,SmoothLocalTest Ω p →
      (∫ x,actualCubeDivergenceVariationalDensity A G p x ∂cubeLebesgue)=
        -(∫ x,p x*f x ∂cubeLebesgue)) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiffOn ℝ ∞ q W ∧ q=ᵐ[cubeLebesgue.restrict W] u :=
  actual_smooth_forced_scalar_same_L2_local Ω x hx A hA sym κ κ0 ell u f u2 fS
    (actual_cube_variational_scalar_gives_same_second_test Ω A hA u f G u₁ g₁ D var)

#print axioms actual_cube_variational_scalar_gives_same_second_test
#print axioms actual_smooth_forced_scalar_same_variational_solution
end
end EMClassification.Tod3.SpinWeak
