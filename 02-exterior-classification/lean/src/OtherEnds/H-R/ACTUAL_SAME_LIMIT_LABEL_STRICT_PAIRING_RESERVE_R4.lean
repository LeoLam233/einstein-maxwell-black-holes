import TOD6_OTHER_END_ACTUAL_OPEN_PREFIX_QUANTITATIVE_PAIRING_RESERVE_R4
open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Continuity on the same label gives the reserve at its first finite
endpoint, so the local strict-pressure construction is still usable. -/
theorem other_end_actual_same_limit_label_strict_pairing_reserve
    (f : ℝ → ℝ) (b a C fEnd : ℝ) (hb : 0 < b)
    (hStart : a+C*b < f 0)
    (hRes : ∀ t ∈ Ico 0 b, f 0 - C*b ≤ f t)
    (hLim : Tendsto f (𝓝[<] b) (𝓝 fEnd)) :
    a < fEnd := by
  have hDom : ∀ᶠ t in 𝓝[<] b, t ∈ Ico (0:ℝ) b := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb),self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht.le,ht'⟩
  have hEnd := le_of_tendsto_of_tendsto tendsto_const_nhds hLim (hDom.mono hRes)
  exact (show a < f 0 - C*b by linarith).trans_le hEnd

end EMClassification
#print axioms EMClassification.other_end_actual_same_limit_label_strict_pairing_reserve