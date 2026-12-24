import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SIGN_CYLINDER_R7
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_ORIGINAL_AMBIENT_QUADRANT_CHART_R8
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- Name the two smooth continued height inequalities on the same
selected original corner side, before pulling them to an arbitrary
marked spacelike cut. The test remains equivalent to the actual side. -/
theorem actual_corner_same_signed_constraints_read_selected_side_on_cylinder
    (D : H.OriginalOneSideCornerJetBox p) :
    ∃ v > (0:ℝ), ∃ c > (0:ℝ),
      ∀ y : OriginalCornerTransversePlane D.axis, y ∈ ball 0 v →
      ∀ t ∈ Ioo (-c) c, ∀ τ : ℝ,
      let x := (y:SpaceModel)+t • D.axis
      (τ,x) ∈ Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R →
      let q := (extChartAt STModel p).symm (extChartAt STModel p p+D.frame (τ,x))
      ((0 < τ - D.lowerSpatialContinuation x ∧ 0 < D.upperSpatialContinuation x - τ) ↔
        D.lip (y:SpaceModel) < t ∧ q ∈ H.outside) := by
  obtain ⟨v,hv,c,hc,hSign⟩ := D.same_box_continued_gap_has_original_side_sign_on_common_cylinder
  refine ⟨v,hv,c,hc,?_⟩
  intro y hy t ht τ
  dsimp only
  intro hBox
  let x := (y:SpaceModel)+t • D.axis
  have hR := hSign y hy t ht
  change (0 < D.actualContinuationGap x ↔ D.lip (y:SpaceModel) < t) ∧
    (D.lip (y:SpaceModel) < t → D.upperSpatialContinuation x = D.bPlus x ∧
       D.lowerSpatialContinuation x = D.bMinus x) at hR
  have hAct := (D.actual (τ,x) hBox).1
  constructor
  · intro h
    have hg : 0 < D.actualContinuationGap x := by
      change 0 < D.upperSpatialContinuation x - D.lowerSpatialContinuation x
      linarith only [h.1,h.2]
    have hl := hR.1.mp hg
    obtain ⟨hP,hQ⟩ := hR.2 hl
    exact ⟨hl,hAct.mpr ⟨by linarith [hQ,h.1],by linarith [hP,h.2]⟩⟩
  · rintro ⟨hl,hq⟩
    obtain ⟨hP,hQ⟩ := hR.2 hl
    obtain ⟨hlow,hup⟩ := hAct.mp hq
    exact ⟨by linarith [hQ,hlow],by linarith [hP,hup]⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_corner_same_signed_constraints_read_selected_side_on_cylinder