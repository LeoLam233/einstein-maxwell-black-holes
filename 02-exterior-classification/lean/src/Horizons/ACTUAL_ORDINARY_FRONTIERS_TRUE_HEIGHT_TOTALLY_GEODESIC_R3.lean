import TOD6_HORIZON_ACTUAL_SAME_REWRITTEN_HEIGHT_TOTALLY_GEODESIC_R6
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- In one common true corner chart the upper height is physically
totally geodesic at each point already known to be on the ordinary
visible sheet. The ambient original metric in the output is the
same unmodified metric as in the common box. -/
theorem ClassificationInput.actual_ordinary_upper_frontier_written_height_totally_geodesic
    (H : ClassificationInput (M:=M) (S:=S))
    (q : M) (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (hL : Injective L)
    (z : SpaceTimeModel) (b : SpaceModel → ℝ) (W : Set SpaceModel) (hW : IsOpen W)
    (hb : ContDiffOn ℝ ∞ b W) {x : SpaceModel} (hx : x ∈ W)
    (hz : z+L (x,b x) ∈ (extChartAt STModel q).target)
    (hPlus : (extChartAt STModel q).symm (z+L (x,b x)) ∈ H.HplusClosed)
    (hFuture : (extChartAt STModel q).symm (z+L (x,b x)) ∈
      chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hGraph : ∀ᶠ y : SpaceModel × ℝ in 𝓝 (x,b x),
      (extChartAt STModel q).symm (z+L y) ∈ H.HplusClosed ↔ y.2 = b y.1) :
    let X := fun y => z+L (y,b y)
    ∀ u v : SpaceModel, ∃ w, fderiv ℝ X x w = immersionSecond (coordTensor H.g q) X x u v := by
  dsimp only
  let e := extChartAt STModel q
  let p := e.symm (z+L (x,b x))
  have hq : p ∈ e.source := e.map_target hz
  have hp : e p = z+L (x,b x) := e.right_inv hz
  have hAffine (y : SpaceModel × ℝ) : e p + L (y-(x,b x)) = z+L y := by
    rw [hp,map_sub]
    abel
  obtain ⟨V,_,_,D,hD⟩ := H.original_future_horizon_smooth_physical_rigidity hPlus hFuture
  have hG : ∀ᶠ y : SpaceModel × ℝ in 𝓝 (x,b x),
      e.symm (e p + L (y-(x,b x))) ∈ H.HplusClosed ↔ y.2 = b y.1 :=
    hGraph.mono (fun y hy => by rw [hAffine]; exact hy)
  have h := D.actual_same_rewritten_height_totally_geodesic hD q hq L hL b W hW x hx hb hG
  have hX : (fun y : SpaceModel => e p+L ((y,b y)-(x,b x))) = fun y => z+L (y,b y) :=
    funext fun y => hAffine (y,b y)
  change (∀ u v : SpaceModel, ∃ w, fderiv ℝ (fun y => e p+L ((y,b y)-(x,b x))) x w =
    immersionSecond (coordTensor H.g q) (fun y => e p+L ((y,b y)-(x,b x))) x u v) at h
  rw [hX] at h
  exact h

/-- The same physical statement at the ordinary lower frontier,
using the actual time reversal only to read the ordinary theorem. -/
theorem ClassificationInput.actual_ordinary_lower_frontier_written_height_totally_geodesic
    (H : ClassificationInput (M:=M) (S:=S))
    (q : M) (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (hL : Injective L)
    (z : SpaceTimeModel) (b : SpaceModel → ℝ) (W : Set SpaceModel) (hW : IsOpen W)
    (hb : ContDiffOn ℝ ∞ b W) {x : SpaceModel} (hx : x ∈ W)
    (hz : z+L (x,b x) ∈ (extChartAt STModel q).target)
    (hMinus : (extChartAt STModel q).symm (z+L (x,b x)) ∈ H.HminusClosed)
    (hPast : (extChartAt STModel q).symm (z+L (x,b x)) ∈
      chronoPast H.g H.timeDirection H.saturatedEnd)
    (hGraph : ∀ᶠ y : SpaceModel × ℝ in 𝓝 (x,b x),
      (extChartAt STModel q).symm (z+L y) ∈ H.HminusClosed ↔ y.2 = b y.1) :
    let X := fun y => z+L (y,b y)
    ∀ u v : SpaceModel, ∃ w, fderiv ℝ X x w = immersionSecond (coordTensor H.g q) X x u v := by
  apply H.horizonTimeReverse.actual_ordinary_upper_frontier_written_height_totally_geodesic
    q L hL z b W hW hb hx hz
  · rwa [H.horizonTimeReverse_future_horizon]
  · rwa [H.horizonTimeReverse_chronoFuture]
  · simpa only [H.horizonTimeReverse_future_horizon] using hGraph

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_ordinary_upper_frontier_written_height_totally_geodesic
#print axioms EMClassification.ClassificationInput.actual_ordinary_lower_frontier_written_height_totally_geodesic
