import TOD6_HORIZON_WEAK_DIVERGENCE_LIPSCHITZ_LIMIT_R4

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- Exact same source and flux are retained when admitting rough
compact tests into the weak inequality. -/
theorem horizon_weak_divergence_source_lipschitz_limit
    {ι : Type*} [Fintype ι] (e : ι → SpaceModel)
    (μ : Measure SpaceModel) (q : ι → SpaceModel → ℝ) (g : SpaceModel → ℝ)
    (hq : ∀ i, Integrable (q i) μ) (hg : Integrable g μ)
    (φ : ℕ → SpaceModel → ℝ) (u : SpaceModel → ℝ) {C M : ℝ}
    (hBound : ∀ n x, ‖fderiv ℝ (φ n) x‖ ≤ C)
    (hVal : ∀ n x, |φ n x| ≤ M)
    (hMeas : ∀ n i, AEStronglyMeasurable (fun x => fderiv ℝ (φ n) x (e i)) μ)
    (hVMeas : ∀ n, AEStronglyMeasurable (φ n) μ)
    (hLim : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (φ n) x (e i))
      atTop (𝓝 (fderiv ℝ u x (e i))))
    (hVLim : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x) atTop (𝓝 (u x)))
    (hWeak : ∀ n, 0 ≤ ∫ x, (∑ i, q i x * fderiv ℝ (φ n) x (e i)) + g x*φ n x ∂μ) :
    0 ≤ ∫ x, (∑ i, q i x * fderiv ℝ u x (e i)) + g x*u x ∂μ := by
  let F := fun n x => (∑ i, q i x * fderiv ℝ (φ n) x (e i)) + g x*φ n x
  let F₀ := fun x => (∑ i, q i x * fderiv ℝ u x (e i)) + g x*u x
  let B := fun x => (∑ i, |q i x| * (C*‖e i‖)) + |g x| * M
  have hB : Integrable B μ :=
    (integrable_finsetSum _ (fun i _ => (hq i).abs.mul_const _)).add (hg.abs.mul_const _)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hSum : AEStronglyMeasurable (fun x => ∑ i, q i x * fderiv ℝ (φ n) x (e i)) μ := by
      convert Finset.aestronglyMeasurable_sum (Finset.univ : Finset ι)
        (fun i _ => (hq i).aestronglyMeasurable.mul (hMeas n i)) using 1
      funext x
      rw [Finset.sum_apply]
      rfl
    exact hSum.add (hg.aestronglyMeasurable.mul (hVMeas n))
  have hFB (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ B x := by
    apply Eventually.of_forall
    intro x
    have hS : ‖∑ i, q i x * fderiv ℝ (φ n) x (e i)‖ ≤ ∑ i, |q i x| * (C*‖e i‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Real.norm_eq_abs (q i x)]
      exact mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hBound n x) (norm_nonneg _))) (abs_nonneg _)
    apply (norm_add_le _ _).trans
    apply add_le_add hS
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hVal n x) (abs_nonneg _)
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (F₀ x)) := by
    filter_upwards [Filter.eventually_all.mpr hLim,hVLim] with x hx hVx
    exact (tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hx i))).add (tendsto_const_nhds.mul hVx)
  exact horizon_weak_test_nonnegative_limit μ F F₀ B hF hB hFB hL hWeak

end
end EMClassification
#print axioms EMClassification.horizon_weak_divergence_source_lipschitz_limit