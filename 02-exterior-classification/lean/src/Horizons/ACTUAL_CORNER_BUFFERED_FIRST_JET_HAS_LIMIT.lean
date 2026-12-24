import TOD6_HORIZON_ACTUAL_CORNER_BUFFERED_JET_UNIFORM_LIMIT
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GRADIENT_PAIR_CLUSTER_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- At the original lip, the actual bounded first jet has one
uniform interior limit. Compactness is only for the finite
physical first-jet fiber and the same Lipschitz estimate fixes
all approaching interior traces. -/
theorem horizon_corner_buffered_actual_first_jet_has_limit
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace Y]
    (f : X → Y) (S : Set X) (K : NNReal) (hLip : LipschitzOnWith K f S)
    (x₀ : X) (hx₀ : x₀ ∈ closure S) (y₀ : Y) (R : ℝ)
    (hBound : ∀ x ∈ S, f x ∈ closedBall y₀ R) :
    ∃ j : Y, Tendsto f (𝓝[S] x₀) (𝓝 j) := by
  obtain ⟨s,hs,hx⟩ := mem_closure_iff_seq_limit.mp hx₀
  obtain ⟨j,_,σ,hσ,hj⟩ := tendsto_subseq_of_frequently_bounded
    (isCompact_closedBall y₀ R).isBounded
    ((Eventually.of_forall (fun n => hBound (s n) (hs n))).frequently)
  exact ⟨j,horizon_corner_buffered_actual_jet_uniform_limit f S K hLip x₀ j
    (s ∘ σ) (fun n => hs (σ n)) (hx.comp hσ.tendsto_atTop) hj⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_buffered_actual_first_jet_has_limit
