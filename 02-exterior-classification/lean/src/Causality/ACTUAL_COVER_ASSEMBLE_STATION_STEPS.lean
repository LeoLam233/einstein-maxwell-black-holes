import CAUSAL_ACTUAL_COVER_CLOSED_STATION_STEP_R3

open Filter
open scoped Topology
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Assemble the actual finite station steps, carrying both the reached
lift and its limit property. This is an induction helper: the station
step is supplied by the actual cover's inverse-chart proof, not a new
hypothesis of the classification theorem. -/
theorem actualCoverProjectedReach_assembleClosedSteps
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (p : Y → D) (N : ℕ) (x : ℕ → D) (u : ℕ → ℕ → Y)
    (a b : Y) (ha : p a = x 0)
    (hstart : Tendsto (u 0) atTop (𝓝 a))
    (hend : Tendsto (u N) atTop (𝓝 b))
    [T2Space Y]
    (hstep : ∀ j < N, ∀ y : Y, p y = x j → Tendsto (u j) atTop (𝓝 y) →
      ∃ z : Y, p z = x (j+1) ∧ ActualCoverProjectedReach g V D p y z ∧
        Tendsto (u (j+1)) atTop (𝓝 z)) :
    ActualCoverProjectedReach g V D p a b := by
  have hjoint (j : ℕ) (hj : j ≤ N) :
      ∃ y : Y, p y = x j ∧ ActualCoverProjectedReach g V D p a y ∧
        Tendsto (u j) atTop (𝓝 y) := by
    induction j with
    | zero =>
      exact ⟨a,ha,Relation.ReflTransGen.refl,hstart⟩
    | succ j ih =>
      have hj' : j < N := Nat.lt_of_succ_le hj
      obtain ⟨y,hy,hr,ht⟩ := ih hj'.le
      obtain ⟨z,hz,hr',ht'⟩ := hstep j hj' y hy ht
      exact ⟨z,hz,hr.trans hr',ht'⟩
  obtain ⟨y,_,hr,ht⟩ := hjoint N le_rfl
  exact tendsto_nhds_unique ht hend ▸ hr

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_assembleClosedSteps
