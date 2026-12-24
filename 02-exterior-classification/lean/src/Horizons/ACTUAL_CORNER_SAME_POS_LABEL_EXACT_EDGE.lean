import TOD6_HORIZON_ACTUAL_CORNER_SAME_POS_LABEL_REACHES_TOP_R2
import TOD2_WEDGE_ACTUAL_EDGE_GRAPH_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A narrow original gap at height zero excludes the common lower
buffer from the upward label. Consequently the exact vertical edge
and its zero value refer to the original gap, not an extension. -/
theorem horizon_corner_same_original_positive_label_exact_edge
    (d F : ℝ → ℝ) (l h κ a₀ top : ℝ)
    (hl : l < a₀) (ha₀ : a₀ < 0) (hh : 0 < h)
    (hD : ContinuousOn d (Ioo l h))
    (W : Set ℝ) (hW : W = {s ∈ Ioo l h | 0 < d s})
    (hF : ContinuousOn F W) (hGap : ∀ s ∈ W, F s ≤ -κ ∨ κ ≤ F s)
    (hJet : ∀ s ∈ W, HasDerivAt d (F s) s) (hκ : 0 < κ)
    (ht : top ∈ W) (hTop : 0 < F top)
    (hSmall : d 0 < κ*(-a₀)) :
    let U := {s | s ∈ W ∧ 0 < F s}
    let e := sInf U
    e ∈ Ioo l h ∧ U = Ioo e h ∧ d e = 0 := by
  dsimp only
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
  have hU (s : ℝ) (hs : s ∈ U) : s ∈ Ioo l h ∧ 0 < d s := by
    simpa only [hW,mem_ofPred_eq] using hs.1
  have hDer (s : ℝ) (hs : s ∈ U) : κ ≤ F s :=
    (hGap s hs.1).resolve_left (not_le_of_gt ((neg_lt_zero.mpr hκ).trans hs.2))
  have hUp (s : ℝ) (hs : s ∈ U) (b : ℝ) (hb : b ∈ Ioo l h) (hsb : s ≤ b) : Icc s b ⊆ U :=
    horizon_corner_same_positive_label_reaches_true_top d F l h κ s b hD W hW hF hGap hJet hκ
      hs.1 hs.2 hb hsb
  have hLower (s : ℝ) (hs : s ∈ U) : a₀ ≤ s := by
    by_contra! hsl
    have hs₀ : s < 0 := hsl.trans ha₀
    have hSub := hUp s hs 0 ⟨hl.trans ha₀,hh⟩ hs₀.le
    have hC : ContinuousOn d (Icc s 0) :=
      hD.mono (fun r hr => ⟨(hU s hs).1.1.trans_le hr.1,hr.2.trans_lt hh⟩)
    have hDeriv : DifferentiableOn ℝ d (Ioo s 0) := fun r hr =>
      (hJet r (hSub (Ioo_subset_Icc_self hr)).1).differentiableAt.differentiableWithinAt
    obtain ⟨r,hr,hSlope⟩ := exists_deriv_eq_slope d hs₀ hC hDeriv
    have hrU := hSub (Ioo_subset_Icc_self hr)
    rw [(hJet r hrU.1).deriv] at hSlope
    have hShock := (le_div_iff₀ (sub_pos.mpr hs₀)).mp (hSlope ▸ hDer r hrU)
    have hWide := mul_lt_mul_of_pos_left (neg_lt_neg hsl) hκ
    linarith only [hShock,hWide,hSmall,(hU s hs).2]
  refine original_wedge_exact_edge_of_upward_component d U l h a₀ hl hUo ⟨top,⟨ht,hTop⟩⟩
    (fun s hs => ⟨hLower s hs,(hU s hs).1.2⟩)
    (fun s hs b hb => hUp s hs b ⟨(hU s hs).1.1.trans hb.1,hb.2⟩ hb.1.le ⟨hb.1.le,le_rfl⟩)
    hD (fun s hs => (hU s hs).2) ?_
  intro s hs hc hp
  exact hClosed ⟨hc,by simpa only [hW,mem_ofPred_eq] using And.intro hs hp⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_original_positive_label_exact_edge
