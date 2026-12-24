import TOD6_OTHER_END_ACTUAL_UNIFORM_CAP_SAME_TWO_SIGNED_ROOT_ROOM_R3_WITH_JETS
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Shrink a real two-root room once, so the whole product lies in the
physical open room and both roots stay strictly below one common
interior height. This uses continuity of the individual roots. -/
theorem other_end_actual_centered_two_root_room_shrinks_with_common_interior_height
    {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace V]
    (F : Y × ℝ → V) (W : Set V) (hF : ContinuousAt F (0,0))
    (hW : W ∈ 𝓝 (F (0,0))) (s t : Y → ℝ)
    (hs : s 0 = 0) (ht : t 0 = 0)
    (hS : ContinuousAt s 0) (hT : ContinuousAt t 0) (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ δ > 0, ∃ τ > 0, δ ≤ r ∧ τ ≤ ρ ∧
      (∀ y ∈ ball 0 δ, s y ∈ Ioo (-τ/2) (τ/2) ∧ t y ∈ Ioo (-τ/2) (τ/2)) ∧
      MapsTo F (ball 0 δ ×ˢ Ioo (-τ) τ) W := by
  obtain ⟨ε,hε,hεF⟩ := Metric.mem_nhds_iff.mp (hF hW)
  let τ := min (ε/2) ρ
  have hτ : 0 < τ := lt_min (by positivity) hρ
  have hS' : ∀ᶠ y in 𝓝 0, s y ∈ Ioo (-τ/2) (τ/2) := by
    apply hS.tendsto
    rw [hs]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  have hT' : ∀ᶠ y in 𝓝 0, t y ∈ Ioo (-τ/2) (τ/2) := by
    apply hT.tendsto
    rw [ht]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨δ,hδ,hMem⟩ := Metric.mem_nhds_iff.mp (hS'.and hT')
  let ζ := min δ (min r (ε/2))
  have hζ : 0 < ζ := lt_min hδ (lt_min hr (by positivity))
  refine ⟨ζ,hζ,τ,hτ,(min_le_right _ _).trans (min_le_left _ _),min_le_right _ _,
    fun y hy => hMem (ball_subset_ball (min_le_left _ _) hy),?_⟩
  rintro ⟨y,z⟩ ⟨hy,hz⟩
  apply hεF
  change max (dist y 0) (dist z 0) < ε
  refine max_lt_iff.mpr ⟨?_,?_⟩
  · exact hy.trans_le (((min_le_right δ (min r (ε/2))).trans (min_le_right r (ε/2))).trans (by linarith))
  · rw [Real.dist_eq,sub_zero,abs_lt]
    have hτ' : τ ≤ ε/2 := min_le_left _ _
    constructor <;> linarith [hz.1,hz.2]

end
end EMClassification
#print axioms EMClassification.other_end_actual_centered_two_root_room_shrinks_with_common_interior_height
