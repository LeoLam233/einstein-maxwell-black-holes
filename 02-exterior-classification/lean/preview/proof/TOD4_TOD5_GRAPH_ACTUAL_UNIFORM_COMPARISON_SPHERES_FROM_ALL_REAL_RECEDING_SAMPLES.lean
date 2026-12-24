import TOD4_GRAPH_ACTUAL_COUNTABLE_COMPACT_EXHAUSTION_DIAGONAL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The comparison-sphere quantifier: if every receding sequence
of actual graph samples has a subsequence with the same physical
model lapse, one comparison sphere works for every existing
graph. A nonexistent graph is not selected, and the constants
are not allowed to depend on the graph being tested. -/
theorem actualGraph_every_receding_same_physical_lapse_limit_pays_uniform_comparison_sphere
    (W : ℕ→Type*) (N Nmodel : ∀ k,W k→ℝ)
    (subseq : ∀ (r : ℕ→ℕ),Tendsto r atTop atTop→∀ w : ∀ n,W (r n),
      ∃ (σ : ℕ→ℕ) (q : ℝ),StrictMono σ ∧
        Tendsto (fun j=>N (r (σ j)) (w (σ j))) atTop (𝓝 q) ∧
        Tendsto (fun j=>Nmodel (r (σ j)) (w (σ j))) atTop (𝓝 q)) :
    ∀ ε>0,∀ᶠ k in atTop,∀ w : W k,|N k w-Nmodel k w|<ε := by
  classical
  intro ε e0
  by_contra bad
  have counter (a : ℕ) : ∃ k≥a,∃ w : W k,ε≤|N k w-Nmodel k w| := by
    by_contra! X
    exact bad (eventually_atTop.2 ⟨a,X⟩)
  choose r hr w LARGE using counter
  have R : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n N
    exact N.trans (hr n)
  obtain ⟨σ,q,_,T,U⟩ := subseq r R w
  have D : Tendsto (fun j=>|N (r (σ j)) (w (σ j))-Nmodel (r (σ j)) (w (σ j))|)
      atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (T.sub U).abs
  have impossible : ε≤0 := ge_of_tendsto D (Eventually.of_forall (fun j=>LARGE (σ j)))
  exact e0.not_ge impossible

/-- Any finite set of genuine comparison ends uses one common
receding threshold, retaining the entire set of actual graph
samples at each end and not just one arbitrary sequence. -/
theorem actualGraph_same_all_finite_comparison_ends_share_the_true_lapse_tolerance
    {I : Type*} [Finite I] (W : I→ℕ→Type*) (N Nmodel : ∀ i k,W i k→ℝ)
    (Q : ∀ i,∀ (r : ℕ→ℕ),Tendsto r atTop atTop→∀ w : ∀ n,W i (r n),
      ∃ (σ : ℕ→ℕ) (q : ℝ),StrictMono σ ∧
        Tendsto (fun j=>N i (r (σ j)) (w (σ j))) atTop (𝓝 q) ∧
        Tendsto (fun j=>Nmodel i (r (σ j)) (w (σ j))) atTop (𝓝 q)) :
    ∀ ε>0,∃ k₀ : ℕ,∀ k≥k₀,∀ i,∀ w : W i k,|N i k w-Nmodel i k w|<ε := by
  intro ε e0
  exact eventually_atTop.1 (Filter.eventually_all.mpr (fun i=>
    actualGraph_every_receding_same_physical_lapse_limit_pays_uniform_comparison_sphere
      (W i) (N i) (Nmodel i) (Q i) ε e0))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_every_receding_same_physical_lapse_limit_pays_uniform_comparison_sphere
#print axioms EMClassification.Tod4.actualGraph_same_all_finite_comparison_ends_share_the_true_lapse_tolerance
