import TOD6_HORIZON_ACTUAL_SAME_REWRITTEN_HORIZON_HEIGHT_SMOOTH
import TOD6_HORIZON_ACTUAL_ORIGINAL_WEDGE_FIBER_VISIBILITY

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- At a positive gap of the original common cone chart, the same
upper height is smooth. The two physical time pieces, the true midpoint
in D∞, and the true old future-horizon rigidity supply the only
ordinary regularity needed here. -/
theorem ClassificationInput.actual_wedge_same_lower_height_smooth_in_positive_gap
    (H : ClassificationInput (M:=M) (S:=S))
    (q : M) (A : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (U : Set (SpaceModel × ℝ)) (hU : IsOpen U)
    (bPlus bMinus : SpaceModel → ℝ) (x : SpaceModel)
    (hGap : bMinus x < bPlus x)
    (hULow : (x,bMinus x) ∈ U) (hUHigh : (x,bPlus x) ∈ U)
    (hUm : (x,(bMinus x+bPlus x)/2) ∈ U)
    (hChart : MapsTo (fun y => z+A y) U (extChartAt STModel q).target)
    (hOut : ∀ y ∈ U, (extChartAt STModel q).symm (z+A y) ∈ H.outside ↔
      bMinus y.1 < y.2 ∧ y.2 < bPlus y.1)
    (hLow : ∀ y ∈ U, (extChartAt STModel q).symm (z+A y) ∈ H.HminusClosed ↔ y.2 = bMinus y.1)
    (hT : ∀ y ∈ U, chartB (coordTensor H.g q) (z+A y) (A (0,1)) (A (0,1)) < 0)
    (hVert : ∀ t u y, (y,t) ∈ U → (y,u) ∈ U → t < u →
      TimelikePiece H.g H.timeDirection ((extChartAt STModel q).symm (z+A (y,t)))
        ((extChartAt STModel q).symm (z+A (y,u)))) :
    ContDiffAt ℝ ∞ bMinus x := by
  let e := extChartAt STModel q
  let c := (x,bMinus x)
  let Φ : ℝ × SpaceModel → M := fun y => e.symm (z+A (y.2,y.1))
  let p := e.symm (z+A c)
  have hTimeP := hT c hULow
  have hc : z+A c ∈ e.target := hChart hULow
  have hq : p ∈ e.source := e.map_target hc
  have hpCoord : e p = z+A c := e.right_inv hc
  have hpLo : p ∈ H.HminusClosed := (hLow c hULow).mpr rfl
  have hm₁ : bMinus x < (bMinus x+bPlus x)/2 := by linarith only [hGap]
  have hm₂ : (bMinus x+bPlus x)/2 < bPlus x := by linarith only [hGap]
  have hMid := (hOut (x,(bMinus x+bPlus x)/2) hUm).mpr ⟨hm₁,hm₂⟩
  have hpP := (H.original_wedge_positive_fiber_has_visible_horizons Φ (bMinus x) (bPlus x) x
    hMid (hVert _ _ _ hULow hUm hm₁) (hVert _ _ _ hUm hUHigh hm₂)).1
  obtain ⟨V,_,_,D,hD⟩ := H.original_past_horizon_smooth_physical_rigidity hpLo hpP
  apply D.actual_ordinary_horizon_same_rewritten_height_smooth hD q hq A bMinus x
  · rw [hpCoord]
    exact hTimeP
  filter_upwards [hU.mem_nhds hULow] with y hy
  have hAffine : e p + A (y-c) = z + A y := by rw [hpCoord,map_sub]; abel
  rw [hAffine]
  rw [H.horizonTimeReverse_future_horizon]
  exact hLow y hy

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_wedge_same_lower_height_smooth_in_positive_gap
