import TOD6_HORIZON_ACTUAL_CORNER_FIXED_ENDPOINT_POSITIVE_SEGMENTS
import TOD6_HORIZON_ACTUAL_CORNER_GRADIENT_SEGMENT_PRICE_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GRADIENT_PAIR_CLUSTER_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Actual paired gradients at original interior points are compared
to a single fixed endpoint in every short overlap cone. The common
target includes both real original height gradients, not only Dgap. -/
theorem horizon_corner_single_original_pair_sequence_compares_to_fixed_target
    (p q : SpaceModel → ℝ) (hD : Continuous (p-q)) (d₀ : (p-q) 0 = 0)
    (x : ℕ → SpaceModel) (hx : Tendsto x atTop (𝓝 0))
    (hPos : ∀ j, 0 < (p-q) (x j))
    (P : SpaceModel →L[ℝ] ℝ)
    (hP : Tendsto (fun j => fderiv ℝ (p-q) (x j)) atTop (𝓝 P))
    (e : SpaceModel) (he : ‖e‖ = 1) (hDir : 0 < P e)
    (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (M : NNReal)
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ContDiffAt ℝ (1+1) p y ∧ ContDiffAt ℝ (1+1) q y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ (p-q)) y‖ ≤ C*((p-q) y+‖fderiv ℝ (p-q) y‖))
    (hBound : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ M) :
    ∃ δ > (0:ℝ), ∀ s ∈ Ioo 0 δ, ∀ᶠ j in atTop,
      dist ((fderiv ℝ p (x j), fderiv ℝ q (x j)) : OriginalCornerGradientPair)
        (fderiv ℝ p (s • e), fderiv ℝ q (s • e)) ≤ (2*(M:ℝ))*s := by
  obtain ⟨δ,hδ,hRays⟩ := horizon_actual_corner_fixed_endpoint_positive_segments
    (p-q) hD d₀ x hx hPos P hP e he hDir R C hR hC (fun y hy hg =>
      (hSmooth y hy hg).1.sub (hSmooth y hy hg).2) hH
  refine ⟨δ,hδ,?_⟩
  intro s hs
  filter_upwards [hRays s hs] with j h
  obtain ⟨w,l,hl,hLen,hw,hEnd,hLine⟩ := h
  have hpT := horizon_corner_same_height_gradient_price_along_written_segment p (x j) w l hl.le M
    (fun t ht => (hSmooth _ (hLine t ht).1 (hLine t ht).2).1)
    (fun t ht => (hBound _ (hLine t ht).1 (hLine t ht).2).1)
  have hqT := horizon_corner_same_height_gradient_price_along_written_segment q (x j) w l hl.le M
    (fun t ht => (hSmooth _ (hLine t ht).1 (hLine t ht).2).2)
    (fun t ht => (hBound _ (hLine t ht).1 (hLine t ht).2).2)
  rw [hEnd,hw,mul_one,norm_sub_rev] at hpT hqT
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  have hB := mul_le_mul_of_nonneg_left hLen M.property
  rw [show (2*(M:ℝ))*s = (M:ℝ)*(2*s) by ring]
  exact max_le (hpT.trans hB) (hqT.trans hB)

end
end EMClassification
#print axioms EMClassification.horizon_corner_single_original_pair_sequence_compares_to_fixed_target
