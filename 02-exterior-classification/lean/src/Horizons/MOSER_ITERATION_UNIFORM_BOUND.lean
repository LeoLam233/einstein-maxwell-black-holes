import TOD6_HORIZON_MOSER_ITERATION_ESS_BOUND

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The bound is selected before the regularization, test, or
sequence of moments. This is the uniform quantifier needed to take
τ down to zero in the true C30R logarithmic argument. -/
theorem horizon_moser_iteration_uniform_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {C M : ℝ} (hC : 1 ≤ C) (hM : 0 < M) :
    ∃ L > 0, ∀ (f : X → ℝ) (a : ℕ → ℝ), Measurable f →
      (∀ᵐ x ∂μ, 0 ≤ f x) → (∀ j, 0 < a j) → a 0 ≤ M →
      (∀ j, a (j+1) ≤ (C*(horizonMoserP j)^4/(horizonMoserGap j)^2) ^
        (horizonMoserP j)⁻¹ * a j) →
      (∀ j, Integrable (fun x => f x^horizonMoserNatP j) μ) →
      (∀ j, (∫ x, f x^horizonMoserNatP j ∂μ) ≤ (a j)^horizonMoserNatP j) →
      ∀ m > L, μ {x | m ≤ f x} = 0 := by
  obtain ⟨e,hs,he,hRead⟩ := horizon_moser_actual_log_factor hC
  let L := Real.exp (∑' j, e j)*M
  have hL : 0 < L := mul_pos (Real.exp_pos _) hM
  refine ⟨L,hL,?_⟩
  intro f a hf h0 ha ha₀ hstep hInt hMom m hm
  have hS (j : ℕ) : a (j+1) ≤ Real.exp (e j)*a j := by rw [hRead]; exact hstep j
  have hB (j : ℕ) : a j ≤ L :=
    (horizon_moser_discrete_bound a e ha he hs hS j).trans
      (mul_le_mul_of_nonneg_left ha₀ (Real.exp_nonneg _))
  apply horizon_ess_bound_of_unbounded_moments μ f hf h0 horizonMoserNatP horizonMoserNatP_atTop
    hL hm hInt
  intro j
  exact (hMom j).trans (pow_le_pow_left₀ (ha j).le (hB j) _)

end
end EMClassification
#print axioms EMClassification.horizon_moser_iteration_uniform_bound