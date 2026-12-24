import TOD6_HORIZON_WEAK_TEST_NONNEG_LIMIT
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- A compactly localized weak divergence inequality passes from
the smooth approximants to an actual Lipschitz test. The coefficients
include the original bounded drift rather than differentiating it. -/
theorem horizon_weak_divergence_lipschitz_limit
    {ι : Type*} [Fintype ι] (e : ι → SpaceModel)
    (μ : Measure SpaceModel) (q : ι → SpaceModel → ℝ)
    (hq : ∀ i, Integrable (q i) μ)
    (φ : ℕ → SpaceModel → ℝ) (u : SpaceModel → ℝ)
    {C : ℝ}
    (hBound : ∀ n x, ‖fderiv ℝ (φ n) x‖ ≤ C)
    (hMeas : ∀ n i, AEStronglyMeasurable (fun x => fderiv ℝ (φ n) x (e i)) μ)
    (hLim : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (φ n) x (e i))
      atTop (𝓝 (fderiv ℝ u x (e i))))
    (hWeak : ∀ n, 0 ≤ ∫ x, ∑ i, q i x * fderiv ℝ (φ n) x (e i) ∂μ) :
    0 ≤ ∫ x, ∑ i, q i x * fderiv ℝ u x (e i) ∂μ := by
  let F := fun n x => ∑ i, q i x * fderiv ℝ (φ n) x (e i)
  let F₀ := fun x => ∑ i, q i x * fderiv ℝ u x (e i)
  let B := fun x => ∑ i, |q i x| * (C*‖e i‖)
  have hB : Integrable B μ :=
    integrable_finsetSum _ (fun i _ => (hq i).abs.mul_const _)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hEq : (∑ i : ι, q i * fun x => fderiv ℝ (φ n) x (e i)) = F n := by
      funext x
      simp only [Finset.sum_apply,Pi.mul_apply,F]
    rw [← hEq]
    exact Finset.aestronglyMeasurable_sum Finset.univ
      (fun i _ => (hq i).aestronglyMeasurable.mul (hMeas n i))
  have hFB (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ B x := by
    apply Eventually.of_forall
    intro x
    calc
      ‖F n x‖ ≤ ∑ i, ‖q i x * fderiv ℝ (φ n) x (e i)‖ := norm_sum_le _ _
      _ ≤ B x := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,Real.norm_eq_abs (q i x)]
        exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hBound n x) (norm_nonneg _))) (abs_nonneg _)
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (F₀ x)) := by
    filter_upwards [Filter.eventually_all.mpr hLim] with x hx
    exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hx i))
  exact horizon_weak_test_nonnegative_limit μ F F₀ B hF hB hFB hL hWeak

end
end EMClassification
#print axioms EMClassification.horizon_weak_divergence_lipschitz_limit
