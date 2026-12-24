import TOD6_HORIZON_WEAK_TEST_NONNEG_LIMIT

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- True squared integrals converge under bounded pointwise convergence
on the same finite measure; used both for the cube and Moser energy. -/
theorem horizon_integral_square_dominated
    (μ : Measure X) [IsFiniteMeasure μ] (u : ℕ → X → ℝ) (v : X → ℝ)
    {B : ℝ}
    (hMeas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ B)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, u n x^2 ∂μ) atTop (𝓝 (∫ x, v x^2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B^2)
  · intro n
    have hEq : (fun x => u n x^2) = u n * u n := by funext x; exact pow_two (u n x)
    rw [hEq]
    exact (hMeas n).mul (hMeas n)
  · exact integrable_const _
  · intro n
    filter_upwards [hBound n] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (u n x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  · exact hLim.mono (fun _ hx => hx.pow 2)

/-- The strict cube Poincaré estimate passes from smooth tests to
bounded Lipschitz tests using the same finite measure and exact
partial derivatives, once those derivatives have been approximated. -/
theorem horizon_poincare_limit_same_measure
    (μ : Measure X) [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    (u : ℕ → X → ℝ) (v : X → ℝ)
    (du : ℕ → ι → X → ℝ) (dv : ι → X → ℝ)
    {B C D m : ℝ}
    (hMeas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hDMeas : ∀ n i, AEStronglyMeasurable (du n i) μ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ B)
    (hDBound : ∀ n i, ∀ᵐ x ∂μ, |du n i x| ≤ D)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hDLim : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n => du n i x) atTop (𝓝 (dv i x))) :
    let mean := fun f : X → ℝ => m * (∫ x, f x ∂μ)
    (∀ n, |mean (u n)| ≤ B) →
    (∀ n, (∫ x, (u n x-mean (u n))^2 ∂μ) ≤ C * ∑ i, ∫ x, du n i x^2 ∂μ) →
    (∫ x, (v x-mean v)^2 ∂μ) ≤ C * ∑ i, ∫ x, dv i x^2 ∂μ := by
  dsimp only
  intro hMeanB hP
  let mean := fun f : X → ℝ => m * (∫ x, f x ∂μ)
  have hMean : Tendsto (fun n => mean (u n)) atTop (𝓝 (mean v)) :=
    tendsto_const_nhds.mul
      (tendsto_integral_of_dominated_convergence (fun _ => B) hMeas (integrable_const _)
        (fun n => (hBound n).mono (fun x hx => by simpa only [Real.norm_eq_abs] using hx)) hLim)
  have hl := horizon_integral_square_dominated μ (fun n x => u n x-mean (u n)) (fun x => v x-mean v)
    (B:=B+B) (fun n => (hMeas n).sub aestronglyMeasurable_const)
    (fun n => (hBound n).mono (fun x hx => (abs_sub _ _).trans (add_le_add hx (hMeanB n))))
    (hLim.mono (fun x hx => hx.sub hMean))
  have hr (i : ι) := horizon_integral_square_dominated μ (fun n => du n i) (dv i)
    (fun n => hDMeas n i) (fun n => hDBound n i) (hDLim i)
  exact le_of_tendsto_of_tendsto hl
    (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun i _ => hr i))) (Eventually.of_forall hP)

end
end EMClassification
#print axioms EMClassification.horizon_integral_square_dominated
#print axioms EMClassification.horizon_poincare_limit_same_measure