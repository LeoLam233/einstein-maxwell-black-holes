import TOD4_GRAPH_LAPSE_NO_ZERO_CLUSTER_R2

namespace EMClassification.Tod4
open Filter Set
open scoped Topology

/-- An element of the closed late-small-lapse set is witnessed by true
stationary graph points. The index always tends to infinity, and the
same points approach the prescribed old event and have lapse tending
to zero. No compactness of the graph family is asserted here. -/
theorem c30rLead14_zero_cluster_selects_original_spacetime_points
    {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ → Y → ℝ) (ε : ℕ → ℝ)
    (he : ∀ k, 0 < ε k) (e0 : Tendsto ε atTop (𝓝 0))
    (pos : ∀ k y, 0 ≤ L k y) (x : Y) (h : ℝ)
    (H : h ∈ graphZeroLapseHeights u L ε x) :
    ∃ (i : ℕ → ℕ) (a : ℕ → Y), (∀ k, k ≤ i k) ∧ Tendsto i atTop atTop ∧
      Tendsto (fun k => (a k, u (i k) (a k))) atTop (𝓝 (x,h)) ∧
      Tendsto (fun k => L (i k) (a k)) atTop (𝓝 0) := by
  classical
  have Q (k : ℕ) : ∃ (j : ℕ) (y : Y), k ≤ j ∧
      dist (y,u j y) (x,h) < ε k ∧ L j y ≤ ε k := by
    obtain ⟨z,Z,D⟩ := Metric.mem_closure_iff.mp (H k) (ε k) (he k)
    obtain ⟨j,hj,U,V⟩ := Z
    refine ⟨j,z.1,hj,?_,V⟩
    rw [← U]
    simpa only [Prod.mk.eta, dist_comm (z.1,z.2)] using D
  choose i a Q using Q
  have ir : Tendsto i atTop atTop := tendsto_atTop_mono (fun n => (Q n).1) tendsto_id
  refine ⟨i,a,fun n => (Q n).1,ir,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (Q n).2.1.le) e0
  · exact squeeze_zero (fun n => pos (i n) (a n)) (fun n => (Q n).2.2) e0

end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_zero_cluster_selects_original_spacetime_points
