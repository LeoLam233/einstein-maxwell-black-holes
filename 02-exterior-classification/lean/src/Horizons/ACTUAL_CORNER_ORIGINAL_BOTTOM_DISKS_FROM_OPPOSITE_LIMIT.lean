import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ARBITRARILY_SMALL_TOP_DISKS

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The opposite limiting branch uses the very same written base
coordinates and the reversed distinguished unit axis. The sign
flip is an exact Fréchet-slot identity. -/
theorem horizon_corner_original_bottom_disks_from_opposite_limit
    (d : SpaceModel → ℝ) (hD : Continuous d) (d₀ : d 0 = 0)
    (x : ℕ → SpaceModel) (hx : Tendsto x atTop (𝓝 0))
    (hPos : ∀ j, 0 < d (x j)) (Q : SpaceModel →L[ℝ] ℝ)
    (hQ : Tendsto (fun j => fderiv ℝ d (x j)) atTop (𝓝 Q))
    (axis : SpaceModel) (hn : ‖axis‖ = 1) (hAxis : Q axis < 0)
    (R C κ : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖))
    (hSigned : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      fderiv ℝ d y axis ≤ -κ ∨ κ ≤ fderiv ℝ d y axis) :
    ∃ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ a ∈ Ioo 0 ε, ∀ y : SpaceModel, ‖y‖ ≤ η*a →
      0 < d ((-a) • axis+y) ∧ fderiv ℝ d ((-a) • axis+y) axis ≤ -κ := by
  have hOpp : 0 < Q (-axis) := by rw [map_neg]; exact neg_pos.mpr hAxis
  have hS (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) R) (hdy : 0 < d y) :
      fderiv ℝ d y (-axis) ≤ -κ ∨ κ ≤ fderiv ℝ d y (-axis) := by
    rw [map_neg]
    rcases hSigned y hy hdy with h|h
    · exact Or.inr (le_neg_of_le_neg h)
    · exact Or.inl (neg_le_neg h)
  obtain ⟨ε,hε,η,hη,hTop⟩ := horizon_corner_original_common_top_disks_arbitrarily_small d hD d₀
    x hx hPos Q hQ (-axis) (by rwa [norm_neg]) hOpp R C κ hR hC hκ hSmooth hH hS
  refine ⟨ε,hε,η,hη,?_⟩
  intro a ha y hy
  obtain ⟨hPos,hNeg⟩ := hTop a ha y hy
  rw [smul_neg,←neg_smul] at hPos hNeg
  rw [map_neg] at hNeg
  exact ⟨hPos,le_neg_of_le_neg hNeg⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_bottom_disks_from_opposite_limit
