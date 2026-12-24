import TOD4_GRAPH_ACTUAL_COUNTABLE_COMPACT_EXHAUSTION_DIAGONAL_R2
import MODEL_FOUNDATION_R3
import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_TRANSITION_SMOOTH_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

set_option maxHeartbeats 2400000 in
/-- C30R, Lemma graphcompact. After one diagonal subsequence has been
selected, the stationary limits on the covered compact exhaustion agree
as genuine smooth germs on the same base, not merely as lists of jets.
Any original native graph equation whose truth depends on its written
germ is inherited by this single global height. -/
theorem actualGraph_the_same_diagonal_limit_is_one_global_smooth_stationary_height_with_all_its_original_written_local_germs
    {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (P : ℕ→Set B) (Po : ∀ k,IsOpen (P k)) (cover : ∀ x,∃ k,x∈P k)
    (u : ℕ→B→ℝ) (d : ℕ→ℕ) (w : ℕ→B→ℝ)
    (smooth : ∀ k,ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ (w k) (P k))
    (same : ∀ k x,x∈P k→Tendsto (fun n=>u (d n) x) atTop (𝓝 (w k x)))
    (Q : B→(SpaceModel→ℝ)→Prop)
    (invariant : ∀ x (f g : SpaceModel→ℝ),
      f =ᶠ[𝓝 ((extChartAt CutModel x) x)] g → Q x g → Q x f)
    (localEq : ∀ k x,x∈P k→Q x (w k∘(extChartAt CutModel x).symm)) :
    ∃ U : B→ℝ,ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ U ∧
      (∀ x,Tendsto (fun n=>u (d n) x) atTop (𝓝 (U x))) ∧
      (∀ k x,x∈P k→(U∘(extChartAt CutModel x).symm)
        =ᶠ[𝓝 ((extChartAt CutModel x) x)] (w k∘(extChartAt CutModel x).symm)) ∧
      ∀ x,Q x (U∘(extChartAt CutModel x).symm) := by
  obtain ⟨U,W,Lim⟩ := actualGraph_same_global_limit_reads_matching_local_values P u d w cover same
  have G (k : ℕ) (x : B) (X : x∈P k) : U =ᶠ[𝓝 x] w k :=
    ((Po k).eventually_mem X).mono fun y Y=>W k y Y
  have S : ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ U := by
    intro x
    obtain ⟨k,K⟩ := cover x
    exact ((smooth k).contMDiffAt ((Po k).mem_nhds K)).congr_of_eventuallyEq (G k x K)
  have E (k : ℕ) (x : B) (X : x∈P k) :
      (U∘(extChartAt CutModel x).symm)
        =ᶠ[𝓝 ((extChartAt CutModel x) x)] (w k∘(extChartAt CutModel x).symm) := by
    let e := extChartAt CutModel x
    have Xs : x∈e.source := mem_extChartAt_source x
    have Xt : e x∈e.target := e.map_source Xs
    have c : ContinuousAt e.symm (e x) :=
      (continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds Xt)
    have T := c.tendsto
    rw [e.left_inv Xs] at T
    exact T.eventually (G k x X)
  refine ⟨U,S,Lim,E,?_⟩
  intro x
  obtain ⟨k,X⟩ := cover x
  exact invariant x _ _ (E k x X) (localEq k x X)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_same_diagonal_limit_is_one_global_smooth_stationary_height_with_all_its_original_written_local_germs
