import TOD6_HORIZON_ACTUAL_CORNER_POSITIVE_LABEL_REL_CLOSED_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

/-- On a written original vertical line, the positive gradient
label extends to the actual top. The gap is not assumed smooth
across the lip, only at the original positive-gap points. -/
theorem horizon_corner_same_positive_label_reaches_true_top
    (d F : ℝ → ℝ) (l h κ a b : ℝ)
    (hD : ContinuousOn d (Ioo l h))
    (W : Set ℝ) (hW : W = {s ∈ Ioo l h | 0 < d s})
    (hF : ContinuousOn F W) (hGap : ∀ s ∈ W, F s ≤ -κ ∨ κ ≤ F s)
    (hJet : ∀ s ∈ W, HasDerivAt d (F s) s) (hκ : 0 < κ)
    (ha : a ∈ W) (haF : 0 < F a) (hb : b ∈ Ioo l h) (hab : a ≤ b) :
    Icc a b ⊆ {s | s ∈ W ∧ 0 < F s} := by
  let U := {s | s ∈ W ∧ 0 < F s}
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hS : s ∈ Ioo l h ∧ 0 < d s := by simpa only [hW,mem_ofPred_eq] using hs
    rw [hW]
    have hn : ∀ᶠ r in 𝓝 s, r ∈ Ioo l h := isOpen_Ioo.mem_nhds hS.1
    exact hn.and ((hD.continuousAt hn).eventually (Ioi_mem_nhds hS.2))
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hn : ∀ᶠ r in 𝓝 s, r ∈ W := hWo.mem_nhds hs.1
    exact hn.and ((hF.continuousAt hn).eventually (Ioi_mem_nhds hs.2))
  have hClosed : closure U ∩ W ⊆ U :=
    horizon_corner_positive_label_relatively_closed hWo hF κ hκ hGap
  refine original_wedge_true_vertical_no_early_exit d U l h κ a b hD hUo ?_ ?_ ?_ hκ ?_ hb hab ⟨ha,haF⟩
  · intro s hs
    have h0 : s ∈ Ioo l h ∧ 0 < d s := by simpa only [hW,mem_ofPred_eq] using hs.1
    exact h0.2
  · intro s hs hsC hsD
    exact hClosed ⟨hsC,by simpa only [hW,mem_ofPred_eq] using And.intro hs hsD⟩
  · intro s hs
    refine ⟨F s,hJet s hs.1,(hGap s hs.1).resolve_left ?_⟩
    exact not_le_of_gt ((neg_lt_zero.mpr hκ).trans hs.2)
  · have h0 : a ∈ Ioo l h ∧ 0 < d a := by simpa only [hW,mem_ofPred_eq] using ha
    exact h0.1

end EMClassification
#print axioms EMClassification.horizon_corner_same_positive_label_reaches_true_top
