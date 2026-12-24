import TOD6_HORIZON_ACTUAL_AUX_NULL_METRIC_PHYSICAL_RECHART
import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Only timelikeness at the actual original point is used.
The compact-edge observer need not be timelike on the entire ambient
manifold; its global smooth extension can vanish far from the edge. -/
theorem ClassificationInput.original_auxiliary_metric_smooth_at_actual_observer_point
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (hO : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    {y : M} (hTime : H.g y (O y) (O y) < 0)
    (p : M) (hp : y ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.originalAuxiliaryNullMetric O p) (extChartAt STModel p y) := by
  let z := extChartAt STModel p y
  have hz := (extChartAt STModel p).map_source hp
  apply horizon_auxiliary_observer_form_smooth_at (chartB (coordTensor H.g p)) (writtenTime O p) z
    ((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz))
    (hO p z hz)
  have hW : writtenTime O p z = chartForward p y (O y) := by
    change chartForward p ((extChartAt STModel p).symm z) (O ((extChartAt STModel p).symm z)) = _
    rw [(extChartAt STModel p).left_inv hp]
  rw [hW,chartB_read_at_source H.g p y hp,chartBackward_forward p y hp]
  exact hTime.ne

theorem ClassificationInput.original_auxiliary_metric_always_symmetric
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (p : M) (z u v : SpaceTimeModel) :
    H.originalAuxiliaryNullMetric O p z u v = H.originalAuxiliaryNullMetric O p z v u := by
  simp only [ClassificationInput.originalAuxiliaryNullMetric,horizon_auxiliary_observer_form_apply]
  rw [chartB_symm H.g H.lorentz p z u v]
  ring

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_auxiliary_metric_smooth_at_actual_observer_point
#print axioms EMClassification.ClassificationInput.original_auxiliary_metric_always_symmetric
