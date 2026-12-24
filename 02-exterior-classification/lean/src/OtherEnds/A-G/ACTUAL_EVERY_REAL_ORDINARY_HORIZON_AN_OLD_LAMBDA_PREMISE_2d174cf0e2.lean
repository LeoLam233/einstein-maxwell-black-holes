import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Off-axis points on the original screen disk belong to the
ordinary stationary horizon, not necessarily to the old cut boundary
Λ. Visibility alone identifies their true one-sided DOC frontier. -/
theorem ClassificationInput.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label
    (H : ClassificationInput (M:=M) (S:=S)) (p:M)
    (hp:p∈H.HplusClosed) (hI:p∈chronoFuture H.g H.timeDirection H.saturatedEnd) : p∈frontier H.outside := by
  obtain ⟨a,ha,hap⟩ := hI
  let F := {y:M|Chronological H.g H.timeDirection a y}
  have hF : IsOpen F := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction a
  rw [frontier,H.actualOutside_isOpen.interior_eq]
  constructor
  · apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨y,hy,hyP⟩ := mem_closure_iff_nhds.mp hp.1 (U∩F) (inter_mem hU (hF.mem_nhds hap))
    exact ⟨y,hy.1,hyP,a,ha,hy.2⟩
  · intro hD
    obtain ⟨z,hz,hpz⟩ := hD.1
    have hOpen := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    apply hp.2
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (hOpen.mem_nhds hpz) (fun y hy => ⟨z,hz,hy⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label
