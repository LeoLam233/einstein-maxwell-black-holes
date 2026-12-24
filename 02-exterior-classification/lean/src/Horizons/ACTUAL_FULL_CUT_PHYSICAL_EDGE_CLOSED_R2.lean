import TOD6_HORIZON_ACTUAL_CUT_CLOSURE_ORIGINAL_EDGE_CLOSED_R2

open Set Filter Function Metric Topology
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The edge of the full original spacelike cut is genuinely
closed in the ambient manifold. This does not introduce any
artificial edge at the truncating sphere. -/
theorem ClassificationInput.actual_full_cut_original_edge_closed
    (H : ClassificationInput (M:=M) (S:=S)) : IsClosed (sliceEdge (range H.cut.inclusion)) := by
  apply horizon_actual_embedding_range_edge_closed H.cut.inclusion H.cut.embedding
  intro x
  let e := extChartAt CutModel x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hy : e x ∈ e.target := e.map_source hx
  have hT : IsOpen e.target := isOpen_extChartAt_target x
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hy)
  let V := e.source ∩ e ⁻¹' ball (e x) (r/2)
  let C := e.symm '' closedBall (e x) (r/2)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hn := (isOpen_extChartAt_source x).mem_nhds hy.1
    exact inter_mem hn (((continuousOn_extChartAt x).continuousAt hn).preimage_mem_nhds
      (isOpen_ball.mem_nhds hy.2))
  have hSub : closedBall (e x) (r/2) ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hR
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono hSub)
  refine ⟨V,C,hV,⟨hx,mem_ball_self (half_pos hr)⟩,hC,?_⟩
  intro y hy
  exact ⟨e y,ball_subset_closedBall hy.2,e.left_inv hy.1⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_full_cut_original_edge_closed
