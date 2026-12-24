import TOD4_S1_ACTUAL_BOUNDED_CAUSAL_ARC_UNIFORM_SUBSEQUENCE

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace EMClassification.Tod4

/-- Countable physical time windows admit one common uniformly
convergent subsequence, by compactness of the countable product
of the genuine Arzelà-Ascoli closures. No independent subsequence
is allowed at a later overlap. -/
theorem actualS1_actual_countable_windows_common_uniform_subsequence
    (X : ℕ→Type*) [∀ j,MetricSpace (X j)] [∀ j,CompactSpace (X j)]
    {Y : Type*} [MetricSpace Y] (K : Set Y) (Kc : IsCompact K)
    (γ : ℕ→∀ j,X j→ᵇY)
    (C : ℕ→NNReal) (L : ∀ n j,LipschitzWith (C j) (γ n j))
    (inside : ∀ n j t,γ n j t∈K) :
    ∃ (b : ∀ j,X j→ᵇY) (φ : ℕ→ℕ),StrictMono φ ∧
      ∀ j,Tendsto (fun n=>γ (φ n) j) atTop (𝓝 (b j)) ∧
        (∀ t,b j t∈K) ∧ LipschitzWith (C j) (b j) := by
  let A (j : ℕ) := range (fun n=>γ n j)
  have K' (j : ℕ) : IsCompact (closure (A j)) := by
    have LC (v : A j) : LipschitzWith (C j) (v.val : X j→Y) := by
      obtain ⟨n,E⟩ := v.property
      exact E ▸ L n j
    have E : Equicontinuous ((↑) : A j→X j→Y) :=
      (LipschitzWith.uniformEquicontinuous ((↑) : A j→X j→Y) (C j) LC).equicontinuous
    exact BoundedContinuousFunction.arzela_ascoli K Kc (A j)
      (fun f t F=>by obtain ⟨n,rfl⟩ := F; exact inside n j t) E
  have P : IsCompact ((univ : Set ℕ).pi (fun j=>closure (A j))) := isCompact_univ_pi K'
  obtain ⟨b,_,φ,Mono,CV⟩ := P.isSeqCompact (x:=γ)
    (fun n j _=>subset_closure (mem_range_self n))
  refine ⟨b,φ,Mono,?_⟩
  intro j
  have T : Tendsto (fun n=>γ (φ n) j) atTop (𝓝 (b j)) :=
    (continuous_apply j).continuousAt.tendsto.comp CV
  have point (t : X j) : Tendsto (fun n=>γ (φ n) j t) atTop (𝓝 (b j t)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto (b j)).comp T
  refine ⟨T,fun t=>Kc.isClosed.mem_of_tendsto (point t)
    (Eventually.of_forall (fun n=>inside (φ n) j t)),?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro s t
  exact le_of_tendsto ((point s).dist (point t))
    (Eventually.of_forall (fun n=>(L (φ n) j).dist_le_mul s t))

end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_countable_windows_common_uniform_subsequence