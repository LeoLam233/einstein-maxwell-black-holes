import TOD6_HORIZON_ACTUAL_CORNER_PAIRED_GRADIENTS_FIXED_TARGET
import TOD6_HORIZON_ACTUAL_CORNER_COMMON_CONE_LIMIT_UNIQUE_R2
import TOD6_HORIZON_ACTUAL_CORNER_LIMITING_PAIRS_AT_MOST_TWO_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GAP_LIMIT_NONZERO_R3

open Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section

set_option maxHeartbeats 750000 in
/-- The original C30R limiting pair argument from the two original
physical Hessian bounds and the (nonzero) relative gap gradient bound.
The passage to at most two retains each of the two limiting covectors. -/
theorem horizon_corner_true_original_limiting_pairs_and_opposition
    (p q : SpaceModel → ℝ) (R C a : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (ha : 0 < a)
    (M K L : NNReal) (hp : LipschitzWith K p) (hq : LipschitzWith L q)
    (d₀ : (p-q) 0 = 0)
    (hW : (0:SpaceModel) ∈ closure (ball 0 R ∩ {x | 0 < (p-q) x}))
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ContDiffAt ℝ (1+1) p y ∧ ContDiffAt ℝ (1+1) q y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ (p-q)) y‖ ≤ C*((p-q) y+‖fderiv ℝ (p-q) y‖))
    (hBound : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ M)
    (hLower : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      a ≤ ‖fderiv ℝ p y - fderiv ℝ q y‖) :
    let S := horizonOriginalCornerGradientPairs (ball 0 R ∩ {x | 0 < (p-q) x}) p q
    (∃ P ∈ S, (∀ x ∈ S, x = P) ∨
      ∃ Q ∈ S, P ≠ Q ∧ (∀ x ∈ S, x = P ∨ x = Q)) ∧
    ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
      ‖A.1-A.2‖⁻¹ • (A.1-A.2) = -(‖B.1-B.2‖⁻¹ • (B.1-B.2)) := by
  dsimp only
  let W := ball (0:SpaceModel) R ∩ {x | 0 < (p-q) x}
  let S := horizonOriginalCornerGradientPairs W p q
  let D := fun A : OriginalCornerGradientPair => (InnerProductSpace.toDual ℝ SpaceModel).symm (A.1-A.2)
  have hS := horizon_actual_corner_original_gradient_limit_pairs_nonempty W p q hW K L hp hq
  have hNon (A : OriginalCornerGradientPair) (hA : A ∈ S) : D A ≠ 0 := by
    have hN := horizon_actual_corner_limit_gap_preserves_positive_lower W p q a ha
      (fun y hy => hLower y hy.1 hy.2) A hA
    exact fun e => hN ((InnerProductSpace.toDual ℝ SpaceModel).symm.injective
      (e.trans (map_zero _).symm))
  have hOpp (A : OriginalCornerGradientPair) (hA : A ∈ S)
      (B : OriginalCornerGradientPair) (hB : B ∈ S) (hAB : A ≠ B) :
      ‖D A‖⁻¹ • D A = -(‖D B‖⁻¹ • D B) := by
    by_contra hn
    obtain ⟨e,he,hDirA,hDirB⟩ :=
      horizon_corner_nonopposite_gradient_limits_have_common_unit_direction (D A) (D B) (hNon A hA) (hNon B hB) hn
    have hRead (Z : OriginalCornerGradientPair) : inner ℝ (D Z) e = (Z.1-Z.2) e :=
      InnerProductSpace.toDual_symm_apply
    rw [hRead] at hDirA hDirB
    have hCont : Continuous (p-q) := hp.continuous.sub hq.continuous
    have hEach (X : ℕ → SpaceModel) (hX : ∀ j, X j ∈ W)
        (hX₀ : Tendsto X atTop (𝓝 0)) (Z : OriginalCornerGradientPair)
        (hZ : Tendsto (fun j => (fderiv ℝ p (X j), fderiv ℝ q (X j))) atTop (𝓝 Z))
        (hDir : 0 < (Z.1-Z.2) e) :
        ∃ δ > (0:ℝ), ∀ s ∈ Ioo 0 δ, ∀ᶠ j in atTop,
          dist ((fderiv ℝ p (X j), fderiv ℝ q (X j)) : OriginalCornerGradientPair)
            (fderiv ℝ p (s • e), fderiv ℝ q (s • e)) ≤ (2*(M:ℝ))*s := by
      have hEq (j : ℕ) : fderiv ℝ (p-q) (X j) = fderiv ℝ p (X j)-fderiv ℝ q (X j) := by
        obtain ⟨h₁,h₂⟩ := hSmooth _ (hX j).1 (hX j).2
        exact (((h₁.differentiableAt (by decide)).hasFDerivAt).sub
          ((h₂.differentiableAt (by decide)).hasFDerivAt)).fderiv
      have hZ' : Tendsto (fun j => fderiv ℝ (p-q) (X j)) atTop (𝓝 (Z.1-Z.2)) :=
        by
          have hZ₀ : Tendsto (fun j : ℕ => (fderiv ℝ p (X j),fderiv ℝ q (X j))) atTop (𝓝 Z) := hZ
          have hZP : Tendsto (fun j => fderiv ℝ p (X j)) atTop (𝓝 Z.1) :=
            continuous_fst.continuousAt.tendsto.comp hZ₀
          have hZQ : Tendsto (fun j => fderiv ℝ q (X j)) atTop (𝓝 Z.2) :=
            continuous_snd.continuousAt.tendsto.comp hZ₀
          have hZsub : Tendsto (fun j => fderiv ℝ p (X j)-fderiv ℝ q (X j)) atTop (𝓝 (Z.1-Z.2)) :=
            hZP.sub hZQ
          exact hZsub.congr (fun j => (hEq j).symm)
      exact horizon_corner_single_original_pair_sequence_compares_to_fixed_target p q hCont d₀
        X hX₀ (fun j => (hX j).2) (Z.1-Z.2) hZ' e he hDir R C hR hC M hSmooth hH hBound
    obtain ⟨u,hu,hU,hAu⟩ := hA
    obtain ⟨v,hv,hV,hBv⟩ := hB
    obtain ⟨δ₁,hδ₁,hCompareA⟩ := hEach u hu hU A hAu hDirA
    obtain ⟨δ₂,hδ₂,hCompareB⟩ := hEach v hv hV B hBv hDirB
    apply hAB
    apply horizon_corner_common_interior_radial_comparison_unique_pair _ _ A B hAu hBv
      (2*(M:ℝ)) (min δ₁ δ₂) (by positivity) (lt_min hδ₁ hδ₂)
    intro s hs
    exact ⟨(fderiv ℝ p (s • e), fderiv ℝ q (s • e)),
      hCompareA s ⟨hs.1,hs.2.trans_le (min_le_left ..)⟩,
      hCompareB s ⟨hs.1,hs.2.trans_le (min_le_right ..)⟩⟩

  refine ⟨horizon_corner_limiting_pairs_at_most_two S hS D hNon hOpp,?_⟩
  intro A hA B hB hAB
  have he := hOpp A hA B hB hAB
  have hNormA : ‖D A‖ = ‖A.1-A.2‖ := (InnerProductSpace.toDual ℝ SpaceModel).symm.norm_map _
  have hNormB : ‖D B‖ = ‖B.1-B.2‖ := (InnerProductSpace.toDual ℝ SpaceModel).symm.norm_map _
  rw [hNormA,hNormB] at he
  apply (InnerProductSpace.toDual ℝ SpaceModel).symm.injective
  simpa only [map_neg,map_smul,D] using he

end
end EMClassification
#print axioms EMClassification.horizon_corner_true_original_limiting_pairs_and_opposition

