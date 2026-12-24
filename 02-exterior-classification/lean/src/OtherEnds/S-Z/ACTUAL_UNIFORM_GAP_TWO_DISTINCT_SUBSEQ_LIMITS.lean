import TOD6_OTHER_END_ACTUAL_ESCAPE_RADIAL_LIMIT_SUBSEQUENCE
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A sequence of bounded true spatial null representatives with fixed
nonzero separation has a paired subsequential limit in two distinct
directions; the same marking is kept for the two rows. -/
theorem other_end_actual_uniform_gap_produces_two_distinct_limiting_directions
    (u v : ℕ → SpaceModel) (C δ : ℝ) (hδ : 0 < δ)
    (hU : ∀ n, ‖u n‖ ≤ C) (hV : ∀ n, ‖v n‖ ≤ C)
    (hUn : Tendsto (fun n => ‖u n‖) atTop (𝓝 1))
    (hVn : Tendsto (fun n => ‖v n‖) atTop (𝓝 1))
    (hGap : ∀ n, δ ≤ dist (u n) (v n)) :
    ∃ p q : SpaceModel, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ p ≠ q ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 p) ∧
        Tendsto (v ∘ σ) atTop (𝓝 q) := by
  let F := fun n => (u n,v n)
  have hF (n : ℕ) : F n ∈ closedBall (0 : SpaceModel × SpaceModel) C := by
    rw [mem_closedBall,dist_zero_right]
    exact max_le (hU n) (hV n)
  obtain ⟨p,_,σ,hσ,hP⟩ := (isCompact_closedBall (0:SpaceModel × SpaceModel) C).isSeqCompact (x:=F) hF
  have hU' : Tendsto (u ∘ σ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hP
  have hV' : Tendsto (v ∘ σ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hP
  have hU₁ : ‖p.1‖ = 1 := tendsto_nhds_unique ((continuous_norm.tendsto p.1).comp hU') (hUn.comp hσ.tendsto_atTop)
  have hV₁ : ‖p.2‖ = 1 := tendsto_nhds_unique ((continuous_norm.tendsto p.2).comp hV') (hVn.comp hσ.tendsto_atTop)
  have hPgap := le_of_tendsto_of_tendsto tendsto_const_nhds (hU'.dist hV') (Eventually.of_forall fun n => hGap (σ n))
  have hn : p.1 ≠ p.2 := by
    intro he
    rw [he,dist_self] at hPgap
    exact (not_lt_of_ge hPgap) hδ
  exact ⟨p.1,p.2,hU₁,hV₁,hn,σ,hσ,hU',hV'⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_uniform_gap_produces_two_distinct_limiting_directions