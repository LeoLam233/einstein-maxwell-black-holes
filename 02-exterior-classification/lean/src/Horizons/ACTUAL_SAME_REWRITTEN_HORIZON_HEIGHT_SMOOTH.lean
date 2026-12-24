import TOD6_HORIZON_ACTUAL_CORNER_RECHART_SAME_PHYSICAL_FRONTIER_R2
import TOD6_HORIZON_ACTUAL_FIXED_BOX_SMOOTH_SAME_GRAPH_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The same actual original horizon height is smooth wherever it is
the ordinary smooth physical null sheet in a true timelike writing.
The implicit root is identified with that height by the exact old
frontier, not by replacement with an unrelated smooth graph. -/
theorem ClassificationInput.ActualHorizonGraphBox.actual_ordinary_horizon_same_rewritten_height_smooth
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon)
    (q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (b : SpaceModel → ℝ) (x : SpaceModel)
    (hTime : chartB (coordTensor H.g q) (extChartAt STModel q p) (L (0,1)) (L (0,1)) < 0)
    (hGraph : ∀ᶠ y in 𝓝 (x,b x),
      (extChartAt STModel q).symm (extChartAt STModel q p+L (y-(x,b x))) ∈ H.HplusClosed
        ↔ y.2 = b y.1) :
    ContDiffAt ℝ ∞ b x := by
  obtain ⟨h₀,hC,hv⟩ := D.actual_rechosen_affine_defining_regular hD q hq L (x,b x) hTime
  refine horizon_fixed_box_same_graph_smooth_from_defining_germ b
    (D.definingInActualTimelikeAffine q L (x,b x)) x h₀ hC hv ?_
  filter_upwards [D.actual_rechosen_affine_defining_frontier q hq L (x,b x),hGraph] with y hy hz
  exact hy.trans hz

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_ordinary_horizon_same_rewritten_height_smooth
