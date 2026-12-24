import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GRADIENT_PAIR_CLUSTER_R3
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1200000 in
theorem horizon_actual_corner_limit_gap_preserves_positive_lower
    (W : Set SpaceModel) (p q : SpaceModel → ℝ)
    (a : ℝ) (ha : 0 < a)
    (hLower : ∀ x ∈ W, a ≤ ‖fderiv ℝ p x - fderiv ℝ q x‖)
    (A : OriginalCornerGradientPair) (hA : A ∈ horizonOriginalCornerGradientPairs W p q) :
    A.1 - A.2 ≠ 0 := by
  obtain ⟨x,hx,_,hLim⟩ := hA
  have hTyped : Tendsto (fun j : ℕ => ((fderiv ℝ p (x j),fderiv ℝ q (x j)) : OriginalCornerGradientPair)) atTop (𝓝 A) := hLim
  have hP : Tendsto (fun j => fderiv ℝ p (x j)) atTop (𝓝 A.1) :=
    continuous_fst.continuousAt.tendsto.comp hTyped
  have hQ : Tendsto (fun j => fderiv ℝ q (x j)) atTop (𝓝 A.2) :=
    continuous_snd.continuousAt.tendsto.comp hTyped
  have hT : Tendsto (fun j => ‖fderiv ℝ p (x j)-fderiv ℝ q (x j)‖)
      atTop (𝓝 ‖A.1-A.2‖) :=
    (hP.sub hQ).norm
  have hf : ∀ j, a ≤ ‖fderiv ℝ p (x j) - fderiv ℝ q (x j)‖ := fun j => hLower (x j) (hx j)
  have h : a ≤ ‖A.1-A.2‖ := ge_of_tendsto' hT hf
  intro he
  rw [he,norm_zero] at h
  exact (not_le_of_gt ha) h

end
end EMClassification

#print axioms EMClassification.horizon_actual_corner_limit_gap_preserves_positive_lower
