import TOD6_HORIZON_GENERATOR_ACTUAL_TERMINAL_BUFFER_CHOICE
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_INVERSE_GERM_LOWER

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A common lower bound in finitely many buffered original charts
gives a lower bound near the endpoint in its own physical chart,
even if the chosen frame chart changes infinitely often. -/
theorem horizon_tube_terminal_chart_lower_from_buffered_family
    {ι X Q E : Type*} [Fintype ι] [TopologicalSpace X]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ι → Set X) (hW : ∀ i, IsClosed (W i))
    {l : Filter ℝ} (p : ℝ → X) (x : X)
    (hp : Tendsto p l (𝓝 x))
    (u : ℝ → Q) (Y : ι → Q → E) (Z : Q → E) (z : E)
    (hZlim : Tendsto (Z ∘ u) l (𝓝 z)) (B : ι → E → E)
    (hBC : ∀ i, x ∈ W i → ContinuousAt (fderiv ℝ (B i)) z)
    (c : ℝ) (hc : 0 < c)
    (hCover : ∀ᶠ t in l, ∃ i, p t ∈ W i ∧
      DifferentiableAt ℝ Z (u t) ∧ DifferentiableAt ℝ (B i) (Z (u t)) ∧
      (Y i =ᶠ[𝓝 (u t)] B i ∘ Z) ∧
      ∀ v, c*‖v‖ ≤ ‖fderiv ℝ (Y i) (u t) v‖) :
    ∃ d > (0:ℝ), ∀ᶠ t in l, ∀ v, d*‖v‖ ≤ ‖fderiv ℝ Z (u t) v‖ := by
  classical
  let C := 1 + ∑ i, ‖fderiv ℝ (B i) z‖
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hB₀ (i : ι) : ‖fderiv ℝ (B i) z‖ < C := by
    have h := Finset.single_le_sum
      (f := fun i => ‖fderiv ℝ (B i) z‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp only [C]
    linarith
  have hBound (i : ι) : ∀ᶠ t in l, x ∈ W i → ‖fderiv ℝ (B i) (Z (u t))‖ ≤ C := by
    by_cases hi : x ∈ W i
    · have h := ((hBC i hi).norm.tendsto.comp hZlim).eventually (Iio_mem_nhds (hB₀ i))
      filter_upwards [h] with t ht _
      exact ht.le
    · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)
  refine ⟨c/C,div_pos hc hC,?_⟩
  filter_upwards [Filter.eventually_all.mpr hBound,
    horizon_finite_closed_chart_buffers_only_terminal hp W hW,hCover] with t ht hT hQ
  obtain ⟨i,hi,hZd,hBd,hSame,hLower⟩ := hQ
  exact horizon_tube_lower_differential_from_inverse_chart_germ
    (Y i) Z (B i) (u t) hZd hBd hSame c C hC hLower (ht i (hT i hi))

end
end EMClassification
#print axioms EMClassification.horizon_tube_terminal_chart_lower_from_buffered_family