import TOD6_HORIZON_ACTUAL_NORMAL_WORLD_COMPACT_LIPSCHITZ_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

theorem log_terminal_contDiffAt {x y : SpaceTimeModel}
    (hx : x ∈ ball z B.r) (hy : y ∈ ball z B.r) :
    ContDiffAt ℝ (1+1) (B.log x) y := by
  have hP : ContDiffAt ℝ (1+1) (fun q : SpaceTimeModel => (x,q)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (B.log_regular hx hy).comp y hP

theorem log_terminal_lipschitz_closed_ball {x : SpaceTimeModel}
    (hx : x ∈ ball z B.r) {r : ℝ} (hr : r < B.r) :
    ∃ N : NNReal, LipschitzOnWith N (B.log x) (closedBall z r) :=
  horizon_C1_uniform_on_compact_convex _ _ (isCompact_closedBall _ _)
    (convex_closedBall _ _) (fun _ hy =>
      (B.log_terminal_contDiffAt hx (closedBall_subset_ball hr hy)).of_le (by decide))

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.log_terminal_contDiffAt
#print axioms EMClassification.ActualNormalBox.log_terminal_lipschitz_closed_ball
