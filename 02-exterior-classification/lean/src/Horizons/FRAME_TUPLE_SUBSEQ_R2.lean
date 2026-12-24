import TOD6_HORIZON_NORM_ESCAPE_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A single subsequence converges in all eight Lorentz-frame
coordinates, so later exact boost identities remain coupled. -/
theorem horizon_frame_tuple_subsequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : ℕ → Fin 8 → E) {C : ℝ}
    (hBound : ∀ᶠ n in atTop, ∀ i, ‖q n i‖ ≤ C) :
    ∃ v : Fin 8 → E, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i, Tendsto (fun n => q (σ n) i) atTop (𝓝 (v i)) := by
  let K := Set.pi (univ : Set (Fin 8)) (fun _ => closedBall (0:E) C)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall (0:E) C)
  have hBall : ∀ᶠ n in atTop, q n ∈ K := by
    filter_upwards [hBound] with n hn
    intro i _
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using hn i)
  obtain ⟨v,_,σ,hσ,hlim⟩ := tendsto_subseq_of_frequently_bounded hK.isBounded hBall.frequently
  exact ⟨v,σ,hσ,fun i => (continuous_apply i).continuousAt.tendsto.comp hlim⟩

end
end EMClassification
#print axioms EMClassification.horizon_frame_tuple_subsequence

