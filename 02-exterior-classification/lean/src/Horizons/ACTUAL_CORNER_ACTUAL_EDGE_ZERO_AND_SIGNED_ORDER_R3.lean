import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_EPIGRAPH_EDGE_LIPSCHITZ_R3

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- The true upgoing edge passes through the original center,
rather than merely a point at the same height as a model edge. -/
theorem horizon_corner_actual_epigraph_edge_center_zero
    (d σ : ℝ → ℝ) (a l h : ℝ) (ha : a ∈ Ioo l h)
    (hl : l < 0) (hh : 0 < h) (hD : d 0 = 0)
    (hRead : ∀ t ∈ Ioo l h, (0 < d t ∧ 0 < σ t) ↔ a < t)
    (hTop : ∃ ε > (0:ℝ), ∀ t ∈ Ioo 0 ε, 0 < d t ∧ 0 < σ t) :
    a = 0 := by
  have hGe : 0 ≤ a := by
    by_contra! hn
    have hp := (hRead 0 ⟨hl,hh⟩).mpr hn
    exact (not_lt_of_ge (le_of_eq hD)) hp.1
  have hLe : a ≤ 0 := by
    by_contra! hn
    obtain ⟨ε,hε,hIn⟩ := hTop
    let t := min ε a / 2
    have ht : 0 < t := half_pos (lt_min hε hn)
    have htε : t < ε := (half_lt_self (lt_min hε hn)).trans_le (min_le_left ..)
    have hta : t < a := (half_lt_self (lt_min hε hn)).trans_le (min_le_right ..)
    have hInside : t ∈ Ioo l h := ⟨hl.trans ht,hta.trans ha.2⟩
    exact (not_lt_of_gt hta) ((hRead t hInside).mp (hIn t ⟨ht,htε⟩))
  exact le_antisymm hLe hGe

/-- Two different signs of the same true gap cannot overlap;
the two original edge heights are ordered before passing to
their common first-order tangent. -/
theorem horizon_corner_true_two_signed_edge_heights_ordered
    (d σ : ℝ → ℝ) (a b l h : ℝ) (ha : a ∈ Ioo l h) (hb : b ∈ Ioo l h)
    (hUp : ∀ t ∈ Ioo l h, (0 < d t ∧ 0 < σ t) ↔ a < t)
    (hDown : ∀ t ∈ Ioo l h, (0 < d t ∧ σ t < 0) ↔ t < b) :
    b ≤ a := by
  by_contra! hn
  let t := (a+b)/2
  have haT : a < t := by dsimp only [t]; linarith only [hn]
  have htB : t < b := by dsimp only [t]; linarith only [hn]
  have ht : t ∈ Ioo l h := ⟨ha.1.trans haT,htB.trans hb.2⟩
  exact (not_lt_of_gt ((hUp t ht).mpr haT).2) ((hDown t ht).mpr htB).2

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_epigraph_edge_center_zero
#print axioms EMClassification.horizon_corner_true_two_signed_edge_heights_ordered
