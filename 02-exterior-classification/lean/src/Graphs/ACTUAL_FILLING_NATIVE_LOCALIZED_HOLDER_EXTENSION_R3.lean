import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_APPROXIMATION_R3
import TOD4_SCHAUDER_ACTUAL_SMOOTH_BUFFERED_LOWER_PRICES_R2

/-! Multiplication by a genuine compactly supported written
cutoff extends the original Hölder load through the boundary
of a buffered chart. No values of the load outside the core
enter the bound, even when one comparison point lies there. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology ContDiff
noncomputable section

theorem actualFilling_true_cutoff_global_Holder_from_same_local_load
    (S : Set SpaceModel) (k f : SpaceModel→ℝ) (α K F : ℝ)
    (K₀ : 0≤K) (F₀ : 0≤F)
    (k0 : ∀ x∉S,k x=0)
    (hk : actualNewtonScalarHolderBound α K k)
    (hf : ActualGraphLocalScalarHolderBound S α F f) :
    actualNewtonScalarHolderBound α (2*K*F) (fun x=>k x*f x) := by
  refine ⟨?_,?_⟩
  · intro x
    change |k x * f x|≤2*K*F
    by_cases hx : x∈S
    · rw [abs_mul]
      exact (mul_le_mul (hk.1 x) (hf.1 x hx) (abs_nonneg _) K₀).trans (by nlinarith only [mul_nonneg K₀ F₀])
    · rw [k0 x hx,zero_mul,abs_zero]
      positivity
  · intro x y
    change |k x*f x-k y*f y|≤(2*K*F)*‖x-y‖^α
    have d₀ : 0≤‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) α
    have dd : ‖y-x‖^α=‖x-y‖^α := by rw [norm_sub_rev]
    by_cases X : x∈S
    · by_cases Y : y∈S
      · have h₁ := mul_le_mul (hk.1 x) (hf.2 x X y Y) (abs_nonneg _) K₀
        have h₂ := mul_le_mul (hk.2 x y) (hf.1 y Y) (abs_nonneg _) (mul_nonneg K₀ d₀)
        rw [show k x*f x-k y*f y=k x*(f x-f y)+(k x-k y)*f y by ring]
        calc
          _ ≤ _ := abs_add_le _ _
          _ = |k x| * |f x-f y|+|k x-k y| * |f y| := by rw [abs_mul,abs_mul]
          _ ≤ K*(F*‖x-y‖^α)+(K*‖x-y‖^α)*F := add_le_add h₁ h₂
          _ = _ := by ring
      · have h := hk.2 x y
        rw [k0 y Y,sub_zero] at h
        have z := mul_le_mul h (hf.1 x X) (abs_nonneg _) (mul_nonneg K₀ d₀)
        rw [k0 y Y,zero_mul,sub_zero,abs_mul]
        exact z.trans (by nlinarith only [mul_nonneg (mul_nonneg K₀ F₀) d₀])
    · by_cases Y : y∈S
      · have h := hk.2 y x
        rw [k0 x X,sub_zero,dd] at h
        have z := mul_le_mul h (hf.1 y Y) (abs_nonneg _) (mul_nonneg K₀ d₀)
        rw [k0 x X,zero_mul,zero_sub,abs_neg,abs_mul]
        exact z.trans (by nlinarith only [mul_nonneg (mul_nonneg K₀ F₀) d₀])
      · rw [k0 x X,k0 y Y,zero_mul,zero_mul,sub_zero,abs_zero]
        positivity

theorem actualFilling_localized_Holder_load_has_same_uniform_smooth_approximants
    (S : Set SpaceModel) (k f : SpaceModel→ℝ) (α K F : ℝ)
    (α₀ : 0<α) (K₀ : 0≤K) (F₀ : 0≤F)
    (k0 : ∀ x∉S,k x=0) (kK : HasCompactSupport k)
    (hk : actualNewtonScalarHolderBound α K k)
    (hf : ActualGraphLocalScalarHolderBound S α F f) :
    ∃ q : ℕ→SpaceModel→ℝ,(∀ n,ContDiff ℝ ∞ (q n)) ∧
      TendstoUniformly q (fun x=>k x*f x) atTop ∧
      ∀ n,actualNewtonScalarHolderBound α (2*K*F) (q n) := by
  let v := fun x=>k x*f x
  have V := actualFilling_true_cutoff_global_Holder_from_same_local_load S k f α K F K₀ F₀ k0 hk hf
  have C : Continuous v := actualNewton_scalarHolder_continuous v α (2*K*F) α₀ V.2
  have s : Function.support v⊆Function.support k :=
    fun x h hk=>h (by change k x*f x=0; rw [show k x=0 from hk,zero_mul])
  exact actualFilling_same_Holder_data_smooth_approximation v
    (C.integrable_of_hasCompactSupport (kK.of_isClosed_subset (isClosed_tsupport _) (closure_mono s))) α (2*K*F) α₀ (by positivity) V

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_cutoff_global_Holder_from_same_local_load
#print axioms EMClassification.Tod4.actualFilling_localized_Holder_load_has_same_uniform_smooth_approximants