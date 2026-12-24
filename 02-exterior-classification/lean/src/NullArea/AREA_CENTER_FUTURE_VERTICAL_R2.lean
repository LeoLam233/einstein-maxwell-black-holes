import NULL_AREA_ACTUAL_BOX_CHART
import NULL_AREA_ACTUAL_VERTICAL_READ_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- An actual centered affine chart whose unit vertical is future-
directed on an open physical neighborhood. A focal point needs no
extra chart regularity beyond the original Lorentz metric. -/
theorem nullArea_center_future_vertical (g : MetricField M)
    (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) (p : M) :
    let e := extChartAt STModel p
    ∃ P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ O : Set M,
      IsOpen O ∧ p ∈ O ∧ O ⊆ e.source ∧
      ∀ y ∈ O, FutureTimelike g V y (chartBackward p y (P (eAxis 0))) := by
  obtain ⟨L,η,hη,δ,hδ,hMap,hVert,hx0,_,_,hOpen,_⟩ :=
    nullFlux_actual_box_with_chart g hg hL V hVc hV p
  let X := Metric.ball (0 : ℝ × SpaceModel) δ
  let J := fluxBoxFrame η hη
  let e := extChartAt STModel p
  let z₀ := e p
  let Φ := chronologyActualFramePoint p L z₀ ∘ J
  let P := nullFluxBoxLinear L η hη
  refine ⟨P,Φ '' X,hOpen X (Subset.refl _) isOpen_ball,
    ⟨0,Metric.mem_ball_self hδ,hx0⟩,?_,?_⟩
  · rintro y ⟨b,hb,rfl⟩
    exact e.map_target (hMap hb)
  · rintro y ⟨b,hb,rfl⟩
    exact nullArea_actual_box_vertical_read g V p L z₀ η hη b
      (hMap hb) (hVert b hb).1 (hVert b hb).2

end
end EMClassification
#print axioms EMClassification.nullArea_center_future_vertical
