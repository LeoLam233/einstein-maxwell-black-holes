import TOD6_HORIZON_ACTUAL_CORNER_ORDINARY_FRONTIERS_CONORMAL_NULL
import TOD6_HORIZON_ACTUAL_BOTH_ORIGINAL_HEIGHTS_PHYSICAL_TG_AT_GAP_R3

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Null covectors on both original sheets over one actual positive
gap, with visibility supplied by the original timelike midpoint
rather than assumed for their corner points. -/
theorem ClassificationInput.actual_wedge_same_original_height_conormals_null_at_gap
    (H : ClassificationInput (M:=M) (S:=S))
    (q : M) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (U : Set (SpaceModel × ℝ)) (hU : IsOpen U)
    (P Q : SpaceModel → ℝ) (x : SpaceModel)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (hGap : Q x < P x)
    (hLo : (x,Q x) ∈ U) (hHi : (x,P x) ∈ U) (hMid : (x,(Q x+P x)/2) ∈ U)
    (hChart : ∀ y ∈ U, z+L (y.2,y.1) ∈ (extChartAt STModel q).target)
    (hRead : ∀ y ∈ U, let w := (extChartAt STModel q).symm (z+L (y.2,y.1))
      (w ∈ H.outside ↔ Q y.1 < y.2 ∧ y.2 < P y.1) ∧
      (w ∈ H.HplusClosed ↔ y.2 = P y.1) ∧
      (w ∈ H.HminusClosed ↔ y.2 = Q y.1))
    (hVert : ∀ t u y, (y,t) ∈ U → (y,u) ∈ U → t < u →
      TimelikePiece H.g H.timeDirection ((extChartAt STModel q).symm (z+L (t,y)))
        ((extChartAt STModel q).symm (z+L (u,y)))) :
    let G := coordTensor H.g q
    let wP := z+L (P x,x)
    let wQ := z+L (Q x,x)
    let kP := chartGradient G (normWedgeConormal L P x) wP
    let kQ := chartGradient G (normWedgeConormal L Q x) wQ
    chartB G wP kP kP = 0 ∧ chartB G wQ kQ kQ = 0 := by
  dsimp only
  let Φ : ℝ × SpaceModel → M := fun y => (extChartAt STModel q).symm (z+L y)
  have h₁ : Q x < (Q x+P x)/2 := by linarith only [hGap]
  have h₂ : (Q x+P x)/2 < P x := by linarith only [hGap]
  have hIn := (hRead _ hMid).1.mpr ⟨h₁,h₂⟩
  obtain ⟨hPast,hFuture⟩ := H.original_wedge_positive_fiber_has_visible_horizons Φ (Q x) (P x) x
    hIn (hVert _ _ _ hLo hMid h₁) (hVert _ _ _ hMid hHi h₂)
  exact ⟨H.actual_ordinary_upper_frontier_written_conormal_null q L z P x hP
    (hChart _ hHi) ((hRead _ hHi).2.1.mpr rfl) hFuture
    ((show ∀ᶠ w in 𝓝 (x,P x), w ∈ U from hU.mem_nhds hHi).mono (fun y hy => (hRead y hy).2.1)),
    H.actual_ordinary_lower_frontier_written_conormal_null q L z Q x hQ
    (hChart _ hLo) ((hRead _ hLo).2.2.mpr rfl) hPast
    ((show ∀ᶠ w in 𝓝 (x,Q x), w ∈ U from hU.mem_nhds hLo).mono (fun y hy => (hRead y hy).2.2))⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_wedge_same_original_height_conormals_null_at_gap
