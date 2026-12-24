import NULL_AREA_ACTUAL_BOX_METRIC
import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The unit coordinate vertical used in the weighted divergence
chart is exactly the original future timelike vertical from the
chronological graph construction. -/
theorem nullArea_actual_box_vertical_read
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (η : ℝ) (hη : η^2 = 1) (b : ℝ × SpaceModel) :
    let J := fluxBoxFrame η hη
    let y := chronologyActualFramePoint p L z₀ (J b)
    let P := nullFluxBoxLinear L η hη
    z₀+L.symm (J b) ∈ (extChartAt STModel p).target →
    chronologyActualFrameMetric g p L z₀ (J b) (J (1,0)) (J (1,0)) < 0 →
    chronologyActualFrameMetric g p L z₀ (J b) (J (1,0))
      (chronologyActualFrameDirection V p L z₀ (J b)) < 0 →
    FutureTimelike g V y (chartBackward p y (P (eAxis 0))) := by
  let J := fluxBoxFrame η hη
  let y := chronologyActualFramePoint p L z₀ (J b)
  let P := nullFluxBoxLinear L η hη
  change _ → _ → _ → FutureTimelike g V y (chartBackward p y (P (eAxis 0)))
  intro hz ht hV
  have hAxis : fluxBoxFrame 1 (by norm_num) (1,0) = eAxis 0 := by
    rw [fluxBoxFrame_vertical]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chronologyFixedTimeVector,eAxis]
    · simp [chronologyFixedTimeVector,eAxis,Fin.succ_ne_zero]
  have hP : P (eAxis 0) = L.symm (J (1,0)) := by
    rw [← hAxis]
    exact nullFluxBoxLinear_apply_frame L η hη (1,0)
  have hy : extChartAt STModel p y = z₀+L.symm (J b) :=
    (extChartAt STModel p).right_inv hz
  have htangent : chartBackward p y (P (eAxis 0)) =
      chronologyActualFrameTangent p L z₀ (J b) (J (1,0)) := by
    unfold chartBackward chronologyActualFrameTangent
    change mfderiv 𝓘(ℝ,SpaceTimeModel) STModel (extChartAt STModel p).symm
      (extChartAt STModel p y) (P (eAxis 0)) = _
    rw [hy,hP]
    rfl
  rw [htangent]
  exact (chronologyActualFrame_coneReadback g V p L z₀ (J b) (J (1,0)) hz).2 ⟨ht,hV⟩

end
end EMClassification
#print axioms EMClassification.nullArea_actual_box_vertical_read
