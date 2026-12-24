import TOD6_HORIZON_LORENTZ_MATRIX_NORM_R4

open Set Filter Function Metric
open scoped Topology BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform written Euclidean bound on the four vectors of a
convergent target Lorentz frame. All coordinate bounds hold
eventually at the same indices. -/
theorem horizon_eventually_bounded_finite_frames
    {ι : Type*} [Fintype ι] (q : ℕ → ι → E) (q₀ : ι → E)
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i))) :
    ∃ Q > 0, ∀ᶠ n in atTop, ∀ i, ‖q n i‖ ≤ Q := by
  let Q := 1 + ∑ i : ι, ‖q₀ i‖
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hEvent (i : ι) : ∀ᶠ n in atTop, q n i ∈ ball (q₀ i) 1 :=
    (hq i).eventually (Metric.ball_mem_nhds _ (by norm_num))
  refine ⟨Q,hQ,?_⟩
  have hAll : ∀ᶠ n in atTop, ∀ i, q n i ∈ ball (q₀ i) 1 :=
    Filter.eventually_all.mpr hEvent
  filter_upwards [hAll] with n hn i
  have hD : ‖q n i - q₀ i‖ < 1 := by rw [← dist_eq_norm]; exact hn i
  have hU := Finset.single_le_sum (f := fun j => ‖q₀ j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  calc
    ‖q n i‖ = ‖(q n i - q₀ i) + q₀ i‖ := by rw [sub_add_cancel]
    _ ≤ ‖q n i - q₀ i‖ + ‖q₀ i‖ := norm_add_le _ _
    _ ≤ Q := by dsimp [Q]; linarith only [hD,hU]

end
end EMClassification
#print axioms EMClassification.horizon_eventually_bounded_finite_frames

