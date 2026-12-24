import TOD6_HORIZON_ACTUAL_ORDINARY_FRONTIERS_TRUE_HEIGHT_TOTALLY_GEODESIC_R3
import TOD6_HORIZON_ACTUAL_WEDGE_SAME_UPPER_HEIGHT_ON_TRUE_GAP

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Both actual frontier heights on the same positive-gap fiber are
totally geodesic in the original physical chart. The visibility
needed by the ordinary horizon theorem is produced by the original midpoint. -/
theorem ClassificationInput.actual_wedge_same_original_heights_totally_geodesic_at_gap
    (H : ClassificationInput (M:=M) (S:=S))
    (q : M) (A : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (hA : Injective A) (z : SpaceTimeModel)
    (U : Set (SpaceModel × ℝ)) (hU : IsOpen U) (W : Set SpaceModel) (hW : IsOpen W)
    (bPlus bMinus : SpaceModel → ℝ) (x : SpaceModel) (hx : x ∈ W)
    (hP : ContDiffOn ℝ ∞ bPlus W) (hM : ContDiffOn ℝ ∞ bMinus W)
    (hGap : bMinus x < bPlus x)
    (hLo : (x,bMinus x) ∈ U) (hHi : (x,bPlus x) ∈ U)
    (hMid : (x,(bMinus x+bPlus x)/2) ∈ U)
    (hChart : MapsTo (fun y => z+A y) U (extChartAt STModel q).target)
    (hOut : ∀ y ∈ U, (extChartAt STModel q).symm (z+A y) ∈ H.outside ↔
      bMinus y.1 < y.2 ∧ y.2 < bPlus y.1)
    (hTop : ∀ y ∈ U, (extChartAt STModel q).symm (z+A y) ∈ H.HplusClosed ↔ y.2 = bPlus y.1)
    (hBot : ∀ y ∈ U, (extChartAt STModel q).symm (z+A y) ∈ H.HminusClosed ↔ y.2 = bMinus y.1)
    (hVert : ∀ t u y, (y,t) ∈ U → (y,u) ∈ U → t < u →
      TimelikePiece H.g H.timeDirection ((extChartAt STModel q).symm (z+A (y,t)))
        ((extChartAt STModel q).symm (z+A (y,u)))) :
    let P := fun y => z+A (y,bPlus y)
    let M := fun y => z+A (y,bMinus y)
    (∀ u v : SpaceModel, ∃ w, fderiv ℝ P x w = immersionSecond (coordTensor H.g q) P x u v) ∧
    ∀ u v : SpaceModel, ∃ w, fderiv ℝ M x w = immersionSecond (coordTensor H.g q) M x u v := by
  dsimp only
  let Φ : ℝ × SpaceModel → M := fun y => (extChartAt STModel q).symm (z+A (y.2,y.1))
  have h₁ : bMinus x < (bMinus x+bPlus x)/2 := by linarith only [hGap]
  have h₂ : (bMinus x+bPlus x)/2 < bPlus x := by linarith only [hGap]
  have hIn := (hOut _ hMid).mpr ⟨h₁,h₂⟩
  obtain ⟨hPast,hFuture⟩ := H.original_wedge_positive_fiber_has_visible_horizons Φ (bMinus x) (bPlus x) x
    hIn (hVert _ _ _ hLo hMid h₁) (hVert _ _ _ hMid hHi h₂)
  have hUt : ∀ᶠ y in 𝓝 (x,bPlus x), y ∈ U := hU.mem_nhds hHi
  have hUb : ∀ᶠ y in 𝓝 (x,bMinus x), y ∈ U := hU.mem_nhds hLo
  exact ⟨H.actual_ordinary_upper_frontier_written_height_totally_geodesic q A hA z bPlus W hW hP hx
    (hChart hHi) ((hTop _ hHi).mpr rfl) hFuture (hUt.mono hTop),
    H.actual_ordinary_lower_frontier_written_height_totally_geodesic q A hA z bMinus W hW hM hx
    (hChart hLo) ((hBot _ hLo).mpr rfl) hPast (hUb.mono hBot)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_wedge_same_original_heights_totally_geodesic_at_gap
