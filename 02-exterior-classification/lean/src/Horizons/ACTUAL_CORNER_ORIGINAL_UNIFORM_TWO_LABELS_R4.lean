import TOD6_HORIZON_ACTUAL_CORNER_AXIS_FOR_OPPOSITE_LIMITS
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_PAIR_EVENTUAL_NEIGHBORHOOD

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The positive-gap set has a single strict magnitude on the
same original vertical derivative near the corner, allowing either
of its two physical labels. The signs are read from the actual
limiting pairs, without adding any smoothness at the corner. -/
theorem horizon_corner_original_gap_derivative_has_uniform_two_labels
    (W : Set SpaceModel) (p q : SpaceModel → ℝ) (K L : NNReal)
    (hp : LipschitzWith K p) (hq : LipschitzWith L q)
    (A : OriginalCornerGradientPair) (hn : A.1-A.2 ≠ 0)
    (hAll : ∀ B ∈ horizonOriginalCornerGradientPairs W p q, B = A ∨
      ∃ k > (0:ℝ), B.1-B.2 = -k • (A.1-A.2))
    (hFinite : ∃ B : OriginalCornerGradientPair,
      ∀ Z ∈ horizonOriginalCornerGradientPairs W p q, Z = A ∨ Z = B) :
    ∃ e : SpaceModel, ‖e‖ = 1 ∧ (0 < (A.1-A.2) e) ∧
      ∃ κ > (0:ℝ), ∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ W →
        (fderiv ℝ p x-fderiv ℝ q x) e ≤ -κ ∨ κ ≤ (fderiv ℝ p x-fderiv ℝ q x) e := by
  obtain ⟨e,he,heA,hOpp⟩ := horizon_corner_axis_signed_for_opposite_limits (A.1-A.2) hn
  obtain ⟨B,hAB⟩ := hFinite
  classical
  let m := fun Z : OriginalCornerGradientPair => (Z.1-Z.2) e
  have hCont : Continuous m :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (continuous_fst.sub continuous_snd)
  let κ := if hB : B ∈ horizonOriginalCornerGradientPairs W p q ∧ B ≠ A
    then min (m A) (-(m B))/2 else (m A)/2
  have hSignB (hB : B ∈ horizonOriginalCornerGradientPairs W p q ∧ B ≠ A) : m B < 0 :=
    hOpp _ ((hAll B hB.1).resolve_left hB.2)
  have hκ : 0 < κ := by
    dsimp only [κ]
    split
    · exact half_pos (lt_min heA (neg_pos.mpr (hSignB ‹_›)))
    · exact half_pos heA
  let U : Set OriginalCornerGradientPair := m ⁻¹' (Iio (-κ) ∪ Ioi κ)
  have hU : IsOpen U := (isOpen_Iio.union isOpen_Ioi).preimage hCont
  have hMA : κ < m A := by
    dsimp only [κ]
    split
    · exact (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num : (0:ℝ) ≤ 2)).trans_lt (half_lt_self heA)
    · exact half_lt_self heA
  have hCover : horizonOriginalCornerGradientPairs W p q ⊆ U := by
    intro Z hZ
    rcases hAB Z hZ with hZA|hZB
    · rw [hZA]
      exact Or.inr hMA
    · have hBmem : B ∈ horizonOriginalCornerGradientPairs W p q := hZB ▸ hZ
      rw [hZB]
      by_cases hBA : B = A
      · exact Or.inr (hBA.symm ▸ hMA)
      · have hB : B ∈ horizonOriginalCornerGradientPairs W p q ∧ B ≠ A := ⟨hBmem,hBA⟩
        have hKB : κ < -(m B) := by
          rw [show κ = min (m A) (-(m B))/2 by dsimp only [κ]; exact ite_eq_left hB]
          exact (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
            (half_lt_self (neg_pos.mpr (hSignB hB)))
        exact Or.inl (by change m B < -κ; linarith only [hKB])
  refine ⟨e,he,heA,κ,hκ,?_⟩
  filter_upwards [horizon_corner_original_pair_eventually_in_any_open_limit_neighborhood W p q K L hp hq U hU hCover]
    with x hX hx
  rcases hX hx with hn|hn
  · exact Or.inl hn.le
  · exact Or.inr hn.le

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_gap_derivative_has_uniform_two_labels
