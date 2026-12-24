import integration_tod3.SpinActualPeriodicByParts
import integration_tod3.SpinActualWeakDivergenceLocalization

/-! Real periodic derivatives and the exact smooth weak divergence
form. It is later applied to Galerkin second-coordinate tests, and
to the H¹ completion against one fixed smooth physical test. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem actual_periodic_axis_directional (T : ℝ) (f : CubePoint→ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ∀ i : Fin 3,∀ x,f (x+T•cubeCoordinate i)=f x)
    (j k : Fin 3) (x : CubePoint) :
    chartDirectional (cubeCoordinate j) f (x+T•cubeCoordinate k) =
      chartDirectional (cubeCoordinate j) f x := by
  let a := T•cubeCoordinate k
  have H := (hf.differentiable (by simp) (x+a)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const a)
  have E : fderiv ℝ (fun y=>f (y+a)) x=fderiv ℝ f x := by
    congr 1
    funext y
    exact p k y
  have h := H.fderiv
  change fderiv ℝ (fun y=>f (y+a)) x=(fderiv ℝ f (x+a)).comp (ContinuousLinearMap.id ℝ CubePoint) at h
  rw [ContinuousLinearMap.comp_id,E] at h
  exact congrArg (fun A : CubePoint→L[ℝ] ℝ=>A (cubeCoordinate j)) h.symm

theorem actual_periodic_mul_flux
    (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ i j k x,A i j (x+T•cubeCoordinate k)=A i j x)
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (sp : ∀ i : Fin 3,∀ x,p (x+T•cubeCoordinate i)=p x) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x=>A i j x*chartDirectional (cubeCoordinate j) p x) ∧
      ∀ k : Fin 3,∀ x,A i j (x+T•cubeCoordinate k)*
        chartDirectional (cubeCoordinate j) p (x+T•cubeCoordinate k) =
        A i j x*chartDirectional (cubeCoordinate j) p x :=
  ⟨(hA i j).mul (smooth_chartDirectional hp _),fun k x=>
    congrArg₂ (·*·) (sA i j k x) (actual_periodic_axis_directional T p hp sp j k x)⟩

theorem actual_periodic_divergence_pairing
    (T : ℝ) (hT : 0<T) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ i j k x,A i j (x+T•cubeCoordinate k)=A i j x)
    (p q : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (sp : ∀ i : Fin 3,∀ x,p (x+T•cubeCoordinate i)=p x)
    (sq : ∀ i : Fin 3,∀ x,q (x+T•cubeCoordinate i)=q x) :
    (∫ x,chartDivergenceScalar A p x*q x ∂actualCubePeriodMeasure T) =
      -(∫ x,∑ i,∑ j,A i j x*chartDirectional (cubeCoordinate j) p x*
        chartDirectional (cubeCoordinate i) q x ∂actualCubePeriodMeasure T) := by
  let μ := actualCubePeriodMeasure T
  let v := fun i j x=>A i j x*chartDirectional (cubeCoordinate j) p x
  let u := fun i j x=>chartDirectional (cubeCoordinate i) (v i j) x*q x
  let w := fun i j x=>v i j x*chartDirectional (cubeCoordinate i) q x
  have V := actual_periodic_mul_flux T A hA sA p hp sp
  have U (i j : Fin 3) : Integrable (u i j) μ :=
    continuous_actual_periodCell_integrable T _ ((smooth_chartDirectional (V i j).1 _).continuous.mul hq.continuous)
  have W (i j : Fin 3) : Integrable (w i j) μ :=
    continuous_actual_periodCell_integrable T _ ((V i j).1.continuous.mul (smooth_chartDirectional hq _).continuous)
  have E (i j : Fin 3) : (∫ x,u i j x ∂μ)=-(∫ x,w i j x ∂μ) :=
    actual_periodCell_axis_byParts T hT (v i j) q (V i j).1 hq (V i j).2 sq i
  have H : (fun x=>chartDivergenceScalar A p x*q x)=(fun x=>∑ i,∑ j,u i j x) := by
    funext x
    simp only [chartDivergenceScalar,Finset.sum_mul,u,v]
  rw [H]
  have S (z : Fin 3→Fin 3→CubePoint→ℝ) (zi : ∀ i j,Integrable (z i j) μ) :
      (∫ x,∑ i,∑ j,z i j x ∂μ)=∑ i,∑ j,(∫ x,z i j x ∂μ) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _=>zi i j)
    · intro i _
      exact integrable_finsetSum _ (fun j _=>zi i j)
  change (∫ x,∑ i,∑ j,u i j x ∂μ)=-(∫ x,∑ i,∑ j,w i j x ∂μ)
  rw [S u U,S w W]
  simp_rw [E,Finset.sum_neg_distrib]

#print axioms actual_periodic_axis_directional
#print axioms actual_periodic_divergence_pairing
end
end EMClassification.Tod3.SpinWeak
