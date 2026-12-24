import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_JET_BOX
import TOD6_HORIZON_ACTUAL_CORNER_BOTH_HEIGHTS_CONORMAL_NULL_AT_GAP_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- Physical nullness along the two actual ordinary heights selected
by the same true one-sided box. The midpoint and timelike vertical
segments are inherited verbatim from the original common chart. -/
theorem same_box_two_physical_heights_null_on_side
    (B : H.OriginalOneSideCornerJetBox p) (y : OriginalCornerVerticalDomain)
    (hy : y ∈ originalWedgeEpigraph B.lip (closedBall (0:SpaceModel) B.v) B.top) :
    let x := originalCornerVerticalAffine B.axis y
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let wP := z+B.frame (B.bPlus x,x)
    let wQ := z+B.frame (B.bMinus x,x)
    let kP := chartGradient G (normWedgeConormal B.frame B.bPlus x) wP
    let kQ := chartGradient G (normWedgeConormal B.frame B.bMinus x) wQ
    chartB G wP kP kP = 0 ∧ chartB G wQ kQ kQ = 0 := by
  dsimp only
  let x := originalCornerVerticalAffine B.axis y
  let z := extChartAt STModel p p
  let U := ball (0:SpaceModel) B.R ×ˢ Ioo (-B.d) B.d
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  obtain ⟨hyS,hyLo,hyHi⟩ := (show y.1 ∈ closedBall (0:SpaceModel) B.v ∧ B.lip y.1 < y.2 ∧ y.2 < B.top from hy)
  have hT : y.2 ∈ Ioo (-B.top) B.top := ⟨(B.sameSide y.1 hyS).1.1.trans hyLo,hyHi⟩
  have hxDef : x = y.2 • B.axis+y.1 := original_corner_vertical_affine_reads_actual_point B.axis y.1 y.2
  have hx : x ∈ ball (0:SpaceModel) B.R := by
    rw [hxDef]
    exact (B.actualMargin y.1 hyS y.2 hT hyLo).1
  have hGap : B.bMinus x < B.bPlus x := by
    rw [hxDef]
    exact sub_pos.mp ((((B.sameSide y.1 hyS).2.2 y.2 hT).mpr hyLo).1)
  obtain ⟨hHi,hLo,hMid⟩ := B.heights x hx
  obtain ⟨hP,hQ,_,_,_⟩ := B.physicalJet x hx (sub_pos.mpr hGap)
  exact H.actual_wedge_same_original_height_conormals_null_at_gap p B.frame z U hU B.bPlus B.bMinus x
    (hP.differentiableAt (by simp)) (hQ.differentiableAt (by simp)) hGap
    ⟨hLo.2,hLo.1⟩ ⟨hHi.2,hHi.1⟩ ⟨hMid.2,hMid.1⟩
    (fun w hw => B.chart ⟨hw.2,hw.1⟩)
    (fun w hw => B.actual (w.2,w.1) ⟨hw.2,hw.1⟩)
    (fun t u w ht hu hlt => B.vertical t u w ⟨ht.2,ht.1⟩ ⟨hu.2,hu.1⟩ hlt)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_two_physical_heights_null_on_side
