import integration_tod3.SpinActualDivergenceTests

/-! The exact weak localization behind the C30R H⁻¹ start for a
Dirac annihilator. A compactly localized scalar component has the
usual divergence principal part, and all additional terms become
genuine zeroth-order and divergence source slots, without taking
any weak derivative of the original L² component. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory TopologicalSpace SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def firstOrderTestLoad (f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (p : CubePoint→ℝ) (x : CubePoint) : ℝ :=
  p x*f x+∑ i,chartDirectional (cubeCoordinate i) p x*F i x

def weakChartDivergenceEquation (μ : Measure CubePoint) (Ω : Opens CubePoint)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (u f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ) : Prop :=
  ∀ p,SmoothLocalTest Ω p→
    (∫ x,chartDivergenceScalar A p x*u x ∂μ)=∫ x,firstOrderTestLoad f F p x ∂μ

def localizedScalarLoad (A : Fin 3→Fin 3→CubePoint→ℝ) (u f χ : CubePoint→ℝ)
    (F : Fin 3→CubePoint→ℝ) (x : CubePoint) : ℝ :=
  χ x*f x+(∑ i,chartDirectional (cubeCoordinate i) χ x*F i x)-chartDivergenceScalar A χ x*u x

def localizedDivergenceLoad (A : Fin 3→Fin 3→CubePoint→ℝ) (u χ : CubePoint→ℝ)
    (F : Fin 3→CubePoint→ℝ) (i : Fin 3) (x : CubePoint) : ℝ :=
  χ x*F i x-chartCutoffFluxWeight A χ i x*u x

theorem local_firstOrderTestLoad_integrable {μ : Measure CubePoint} {Ω : Opens CubePoint}
    {p f : CubePoint→ℝ} {F : Fin 3→CubePoint→ℝ}
    (hp : SmoothLocalTest Ω p) (hf : LocallyIntegrableOn f Ω μ)
    (hF : ∀ i,LocallyIntegrableOn (F i) Ω μ) :
    Integrable (firstOrderTestLoad f F p) μ := by
  have A (i : Fin 3) : Integrable (fun x=>chartDirectional (cubeCoordinate i) p x*F i x) μ :=
    (hp.directional (cubeCoordinate i)).integrable_mul (hF i)
  have J (T : Finset (Fin 3)) : Integrable (fun x=>∑ i∈T,chartDirectional (cubeCoordinate i) p x*F i x) μ := by
    classical
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
    | @insert i T hi IH =>
      have e : (fun x=>∑ j∈insert i T,chartDirectional (cubeCoordinate j) p x*F j x) =
          (fun x=>chartDirectional (cubeCoordinate i) p x*F i x)+
            (fun x=>∑ i∈T,chartDirectional (cubeCoordinate i) p x*F i x) := by
        funext x
        change (∑ j∈insert i T,chartDirectional (cubeCoordinate j) p x*F j x)=
          chartDirectional (cubeCoordinate i) p x*F i x+∑ i∈T,chartDirectional (cubeCoordinate i) p x*F i x
        rw [Finset.sum_insert hi]
      rw [e]
      exact (A i).add IH
  exact (hp.integrable_mul hf).add (J Finset.univ)

theorem localized_load_exact
    (A : Fin 3→Fin 3→CubePoint→ℝ) (u f χ p : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) (x : CubePoint) :
    firstOrderTestLoad (localizedScalarLoad A u f χ F) (localizedDivergenceLoad A u χ F) p x =
      firstOrderTestLoad f F (fun y=>χ y*p y) x-
        (p x*chartDivergenceScalar A χ x+chartDivergenceCross A χ p x)*u x := by
  unfold firstOrderTestLoad localizedScalarLoad localizedDivergenceLoad
  simp_rw [chartDirectional_mul _ hχ hp,chart_divergence_cross_flux]
  simp only [add_mul,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  have F₁ : (∑ i,p x*(chartDirectional (cubeCoordinate i) χ x*F i x)) =
      ∑ i,chartDirectional (cubeCoordinate i) χ x*p x*F i x :=
    Finset.sum_congr rfl (fun i _=>by ring)
  have F₂ : (∑ i,chartDirectional (cubeCoordinate i) p x*(χ x*F i x)) =
      ∑ i,χ x*chartDirectional (cubeCoordinate i) p x*F i x :=
    Finset.sum_congr rfl (fun i _=>by ring)
  have F₃ : (∑ i,chartDirectional (cubeCoordinate i) p x*(chartCutoffFluxWeight A χ i x*u x)) =
      ∑ i,chartCutoffFluxWeight A χ i x*chartDirectional (cubeCoordinate i) p x*u x :=
    Finset.sum_congr rfl (fun i _=>by ring)
  rw [F₁,F₂,F₃]
  ring

set_option maxHeartbeats 1800000 in
theorem actual_weak_chart_divergence_localization
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (u f χ : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hU : LocallyIntegrableOn u Ω μ) (hf : LocallyIntegrableOn f Ω μ)
    (hF : ∀ i,LocallyIntegrableOn (F i) Ω μ)
    (hχ : SmoothLocalTest Ω χ) (D : weakChartDivergenceEquation μ Ω A u f F)
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) :
    (∫ x,chartDivergenceScalar A p x*(χ x*u x) ∂μ) =
      ∫ x,firstOrderTestLoad (localizedScalarLoad A u f χ F)
        (localizedDivergenceLoad A u χ F) p x ∂μ := by
  let ψ := fun y=>χ y*p y
  let E := fun y=>p y*chartDivergenceScalar A χ y+chartDivergenceCross A χ p y
  have hψ : SmoothLocalTest Ω ψ := hχ.mul_right hp
  have hE : SmoothLocalTest Ω E :=
    ((chart_divergence_test A hA hχ).mul_left hp).add_real (chart_divergence_cross_test A hA hχ hp)
  have EI := hE.integrable_mul hU
  have DI := (chart_divergence_test A hA hψ).integrable_mul hU
  have FI := local_firstOrderTestLoad_integrable hψ hf hF
  have L (x : CubePoint) : chartDivergenceScalar A p x*(χ x*u x) =
      chartDivergenceScalar A ψ x*u x-E x*u x := by
    unfold ψ E
    rw [actual_chart_divergence_cutoff_product A χ p hA hχ.1 hp]
    ring
  simp_rw [L,localized_load_exact A u f χ p F hχ.1 hp]
  change (∫ x,chartDivergenceScalar A ψ x*u x-E x*u x ∂μ) =
    ∫ x,firstOrderTestLoad f F ψ x-E x*u x ∂μ
  rw [integral_sub DI EI,integral_sub FI EI,D ψ hψ]

#print axioms actual_weak_chart_divergence_localization
end
end EMClassification.Tod3.SpinWeak
