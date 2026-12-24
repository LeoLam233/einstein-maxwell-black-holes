import TOD6_HORIZON_PHYSICAL_GRAPH_GAP_WEAK_ON_COMPACT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- The drift from moving the physical graph height is bounded
directly by the actual vertical derivatives and upper graph slope,
uniformly over the exact interpolation. -/
theorem horizon_actual_graph_drift_uniform_bound
    (G : Cov2) (b w : SpaceModel → ℝ) {K : Set SpaceModel} {T A₀ C₀ W₀ : ℝ}
    (hA₀ : 0 ≤ A₀) (_hW₀ : 0 ≤ W₀)
    (hBox : ∀ x ∈ K, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hA : ∀ x ∈ K, ∀ t ∈ Icc (-T) T, ∀ i j,
      |deriv (fun u => horizonPhysicalGraphA G x i u j) t| ≤ A₀)
    (hC : ∀ x ∈ K, ∀ t ∈ Icc (-T) T, ∀ i, |deriv (horizonPhysicalGraphC G x i) t| ≤ C₀)
    (hW : ∀ x ∈ K, ∀ i, |fderiv ℝ w x (nullAreaWrittenAxis i)| ≤ W₀) :
    ∀ x ∈ K, ∀ i,
      |∫ θ in (0:ℝ)..1,
        (∑ j : Fin 3, deriv (fun u => horizonPhysicalGraphA G x i u j)
          (b x+θ*(w x-b x))*fderiv ℝ w x (nullAreaWrittenAxis j))+
        deriv (horizonPhysicalGraphC G x i) (b x+θ*(w x-b x))| ≤ 3*A₀*W₀+C₀ := by
  intro x hx i
  have hPoint (θ : ℝ) (hθ : θ ∈ uIcc (0:ℝ) 1) :
      ‖(∑ j : Fin 3, deriv (fun u => horizonPhysicalGraphA G x i u j)
          (b x+θ*(w x-b x))*fderiv ℝ w x (nullAreaWrittenAxis j))+
        deriv (horizonPhysicalGraphC G x i) (b x+θ*(w x-b x))‖ ≤ 3*A₀*W₀+C₀ := by
    have hT : b x+θ*(w x-b x) ∈ Icc (-T) T := by
      rw [uIcc_of_le zero_le_one] at hθ
      obtain ⟨hb,hw⟩ := hBox x hx
      refine ⟨?_,?_⟩
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hθ.2),
          mul_nonneg (sub_nonneg.mpr hw.1) hθ.1]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hθ.2),
          mul_nonneg (sub_nonneg.mpr hw.2) hθ.1]
    apply (norm_add_le _ _).trans
    apply add_le_add _ (by rw [Real.norm_eq_abs]; exact hC x hx _ hT i)
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3, A₀*W₀ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul (hA x hx _ hT i j) (hW x hx j) (abs_nonneg _) hA₀
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hPoint t (uIoc_subset_uIcc ht)))

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_drift_uniform_bound