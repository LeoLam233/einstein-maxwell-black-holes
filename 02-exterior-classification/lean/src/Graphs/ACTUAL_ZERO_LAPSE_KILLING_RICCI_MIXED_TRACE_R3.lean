import TOD4_GRAPH_ACTUAL_ANGLE_CONTRACTED_CODAZZI_R2

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxRecDepth 3800 in
set_option maxHeartbeats 900000 in
theorem actualGraph_Killing_mixed_curvature_written_one_slot
    {G : Cov2} {x : SpaceTimeModel} (M : MetricConnectionAt G x)
    (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (a n b : SpaceTimeModel) :
    normLowerCurvature G x a n b a= -chartB G x n (normChartCurvature G x a b a) := by
  calc
    _ = normLowerCurvature G x b a a n :=
      norm_actual_curvature_exchange_pairs M near a n b a
    _ = -normLowerCurvature G x a b a n :=
      norm_actual_curvature_antisymm_first G x b a a n
    _ = -chartB G x n (normChartCurvature G x a b a) := by
      unfold normLowerCurvature
      rw [M.symm (normChartCurvature G x a b a) n]

set_option maxRecDepth 3800 in
theorem actualGraph_Killing_frame_curvature_trace_symmetric_slots
    {G : Cov2} {x : SpaceTimeModel} (M : MetricConnectionAt G x)
    (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel) (orth : ∀ i j,chartB G x (e i) (e j)=normDFrame i j)
    (j : Ix3) :
    (∑ i : Ix3,normLowerCurvature G x (e i.succ) (e 0) (e j.succ) (e i.succ)) =
      normActualHamiltonianRicci G x e 0 j.succ :=
  (Finset.sum_congr rfl fun i _=>actualGraph_Killing_mixed_curvature_written_one_slot M near
    (e i.succ) (e 0) (e j.succ)).trans (actualGraph_angle_Ricci_mixed_trace M near e orth j).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_mixed_curvature_written_one_slot
#print axioms EMClassification.Tod4.actualGraph_Killing_frame_curvature_trace_symmetric_slots
