import TOD6_ACTUAL_VISIBLE_HORIZON_ORIENTED_BOUNDED_GRAPH
import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The same selected box for the weak area identity carries its actual
future-oriented vertical axis. Retain the orientation rather than just
its negative square when constructing the generator tube. -/
theorem actual_open_future_horizon_oriented_graph_box
    {R : ℝ} (hU : IsOpen (H.rayRegion R)) {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ D : H.ActualHorizonGraphBox p (H.rayRegion R),
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.L (eAxis 0))) := by
  obtain ⟨L,b,C,hb,hb₀,hB,hT,hFuture,hSide⟩ :=
    H.actual_visible_future_horizon_DOC_oriented_bounded_graph hp hpI
  have hpU := H.actual_open_future_horizon_in_rayRegion R hp hpI
  obtain ⟨s,hs,hMap,hPast,hV⟩ := H.actual_horizon_past_graph_ball hpI hU hpU L b hSide
  exact ⟨⟨L,b,C,hb,hb₀,hB,hT,hSide,s,hs,hMap,hPast,hV⟩,hFuture⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_open_future_horizon_oriented_graph_box