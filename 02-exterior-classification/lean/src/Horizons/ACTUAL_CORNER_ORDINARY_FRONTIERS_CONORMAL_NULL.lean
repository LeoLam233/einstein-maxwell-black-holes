import TOD6_HORIZON_ACTUAL_CORNER_SAME_REWRITTEN_HEIGHT_CONORMAL_NULL_R3
import TOD6_HORIZON_ACTUAL_ORDINARY_FRONTIERS_TRUE_HEIGHT_TOTALLY_GEODESIC_R3

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.actual_ordinary_upper_frontier_written_conormal_null
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (z : SpaceTimeModel) (b : SpaceModel → ℝ) (x : SpaceModel)
    (hb : DifferentiableAt ℝ b x)
    (hz : z+L (b x,x) ∈ (extChartAt STModel q).target)
    (hPlus : (extChartAt STModel q).symm (z+L (b x,x)) ∈ H.HplusClosed)
    (hFuture : (extChartAt STModel q).symm (z+L (b x,x)) ∈
      chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hGraph : ∀ᶠ y : SpaceModel × ℝ in 𝓝 (x,b x),
      (extChartAt STModel q).symm (z+L (y.2,y.1)) ∈ H.HplusClosed ↔ y.2 = b y.1) :
    let w := z+L (b x,x)
    let G := coordTensor H.g q
    let k := chartGradient G (normWedgeConormal L b x) w
    chartB G w k k = 0 := by
  dsimp only
  let e := extChartAt STModel q
  let p := e.symm (z+L (b x,x))
  have hq : p ∈ e.source := e.map_target hz
  have hp : e p = z+L (b x,x) := e.right_inv hz
  have hAffine (y : SpaceModel × ℝ) : e p + L ((y.2,y.1)-(b x,x)) = z+L (y.2,y.1) := by
    rw [hp,map_sub]
    abel
  obtain ⟨V,_,_,D,hD⟩ := H.original_future_horizon_smooth_physical_rigidity hPlus hFuture
  have hG : ∀ᶠ y : SpaceModel × ℝ in 𝓝 (x,b x),
      e.symm (e p + L ((y.2,y.1)-(b x,x))) ∈ H.HplusClosed ↔ y.2 = b y.1 :=
    hGraph.mono (fun y hy => by rw [hAffine]; exact hy)
  have h := D.actual_same_rewritten_height_conormal_null hD q hq L b x hb hG
  change chartB (coordTensor H.g q) (e p) _ _ = 0 at h
  rw [hp] at h
  exact h

theorem ClassificationInput.actual_ordinary_lower_frontier_written_conormal_null
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (z : SpaceTimeModel) (b : SpaceModel → ℝ) (x : SpaceModel)
    (hb : DifferentiableAt ℝ b x)
    (hz : z+L (b x,x) ∈ (extChartAt STModel q).target)
    (hMinus : (extChartAt STModel q).symm (z+L (b x,x)) ∈ H.HminusClosed)
    (hPast : (extChartAt STModel q).symm (z+L (b x,x)) ∈
      chronoPast H.g H.timeDirection H.saturatedEnd)
    (hGraph : ∀ᶠ y : SpaceModel × ℝ in 𝓝 (x,b x),
      (extChartAt STModel q).symm (z+L (y.2,y.1)) ∈ H.HminusClosed ↔ y.2 = b y.1) :
    let w := z+L (b x,x)
    let G := coordTensor H.g q
    let k := chartGradient G (normWedgeConormal L b x) w
    chartB G w k k = 0 := by
  apply H.horizonTimeReverse.actual_ordinary_upper_frontier_written_conormal_null q L z b x hb hz
  · rwa [H.horizonTimeReverse_future_horizon]
  · rwa [H.horizonTimeReverse_chronoFuture]
  · simpa only [H.horizonTimeReverse_future_horizon] using hGraph

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_ordinary_upper_frontier_written_conormal_null
#print axioms EMClassification.ClassificationInput.actual_ordinary_lower_frontier_written_conormal_null
