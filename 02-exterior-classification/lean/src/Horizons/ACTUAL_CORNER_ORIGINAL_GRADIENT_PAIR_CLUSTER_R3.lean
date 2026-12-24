import TOD6_HORIZON_FRAME_TUPLE_SUBSEQ_R2
import TOD6_HORIZON_ACTUAL_CORNER_GAP_ACCUMULATION_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

abbrev OriginalCornerGradientPair := (SpaceModel →L[ℝ] ℝ) × (SpaceModel →L[ℝ] ℝ)

/-- A limit of the *two* original height gradients along the true
positive gap, not just a limit of their difference. -/
def horizonOriginalCornerGradientPairs
    (W : Set SpaceModel) (p q : SpaceModel → ℝ) : Set OriginalCornerGradientPair :=
  {A | ∃ x : ℕ → SpaceModel, (∀ j, x j ∈ W) ∧ Tendsto x atTop (𝓝 0) ∧
    Tendsto (fun j => (fderiv ℝ p (x j),fderiv ℝ q (x j))) atTop (𝓝 A)}

theorem horizon_actual_corner_original_gradient_limit_pairs_nonempty
    (W : Set SpaceModel) (p q : SpaceModel → ℝ)
    (hW : (0:SpaceModel) ∈ closure W)
    (K L : NNReal) (hp : LipschitzWith K p) (hq : LipschitzWith L q) :
    (horizonOriginalCornerGradientPairs W p q).Nonempty := by
  obtain ⟨x,hx,hLim⟩ := mem_closure_iff_seq_limit.mp hW
  let z : ℕ → OriginalCornerGradientPair := fun j => (fderiv ℝ p (x j),fderiv ℝ q (x j))
  let B := closedBall (0:OriginalCornerGradientPair) (max (K:ℝ) L)
  have hBox : ∀ j, z j ∈ B := by
    intro j
    apply mem_closedBall_zero_iff.mpr
    change max ‖fderiv ℝ p (x j)‖ ‖fderiv ℝ q (x j)‖ ≤ max (K:ℝ) L
    exact max_le_max (norm_fderiv_le_of_lipschitz ℝ hp) (norm_fderiv_le_of_lipschitz ℝ hq)
  obtain ⟨A,_,σ,hσ,hA⟩ := tendsto_subseq_of_frequently_bounded
    (isCompact_closedBall (0:OriginalCornerGradientPair) (max (K:ℝ) L)).isBounded
    (Eventually.of_forall hBox).frequently
  exact ⟨A,x ∘ σ,fun j => hx (σ j),hLim.comp hσ.tendsto_atTop,hA⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_original_gradient_limit_pairs_nonempty
