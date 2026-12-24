import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_JET_CONVERGENCE_R3

/-! On one sufficiently small original chart, the same
mollified graph jets enter a single compact convex jet ball.
Discard a common finite prefix, independent of the direction. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_eventual_compact_same_jet_ball
    {X Y : Type*} [PseudoMetricSpace Y]
    (J : ℕ→X→Y) (j : X→Y) (S : Set X) (j₀ : Y) (r : ℝ) (hr : 0<r)
    (in₀ : ∀ x∈S,j x∈closedBall j₀ (r/2))
    (L : TendstoUniformlyOn J j atTop S) :
    ∃ N : ℕ,∀ n,∀ x∈S,J (n+N) x∈closedBall j₀ r := by
  obtain ⟨N,p⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp L) (r/2) (half_pos hr))
  refine ⟨N,fun n x hx=>?_⟩
  have P := p (n+N) (Nat.le_add_left N n) x hx
  rw [dist_comm] at P
  have K := mem_closedBall.1 (in₀ x hx)
  apply mem_closedBall.2
  exact (dist_triangle _ (j x) _).trans (by linarith only [P,K])

theorem actualGraph_atTop_discard_finite_prefix (N : ℕ) :
    Tendsto (fun n : ℕ=>n+N) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with n hn
  exact hn.trans (Nat.le_add_right n N)

theorem actualGraph_uniformOn_discard_same_finite_prefix
    {X Y : Type*} [PseudoMetricSpace Y]
    {J : ℕ→X→Y} {j : X→Y} {S : Set X}
    (h : TendstoUniformlyOn J j atTop S) (N : ℕ) :
    TendstoUniformlyOn (fun n=>J (n+N)) j atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact (actualGraph_atTop_discard_finite_prefix N).eventually (h ε hε)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_eventual_compact_same_jet_ball
#print axioms EMClassification.Tod4.actualGraph_atTop_discard_finite_prefix
#print axioms EMClassification.Tod4.actualGraph_uniformOn_discard_same_finite_prefix
