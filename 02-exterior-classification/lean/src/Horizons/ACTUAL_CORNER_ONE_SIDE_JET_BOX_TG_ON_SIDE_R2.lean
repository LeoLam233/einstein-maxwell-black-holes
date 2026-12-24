import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_WINDOW_R2
import TOD6_HORIZON_ACTUAL_BOTH_ORIGINAL_HEIGHTS_PHYSICAL_TG_AT_GAP_R3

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

omit [MeasurableSpace M] [BorelSpace M] in theorem same_box_actual_positive_spatial_window_read
    (D : H.OriginalOneSideCornerJetBox p) (x : SpaceModel) (hx : x ∈ D.physicalSpatialJetWindow) :
    x ∈ ball (0:SpaceModel) D.R ∧ D.bMinus x < D.bPlus x := by
  let y := originalCornerVerticalTrueRightInverse D.axis D.unit_axis x
  let A := originalCornerVerticalAffine D.axis
  obtain ⟨_,hy,hl,ht⟩ := (show y ∈ D.room ∩ originalWedgeEpigraph D.lip
    (ball (0:SpaceModel) D.v) D.top from hx)
  have hB := ball_subset_closedBall hy
  have hT : y.2 ∈ Ioo (-D.top) D.top := ⟨(D.sameSide y.1 hB).1.1.trans hl,ht⟩
  have hR : A y = x := original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis x
  have hA : A y = y.2 • D.axis+y.1 :=
    original_corner_vertical_affine_reads_actual_point D.axis y.1 y.2
  rw [←hR,hA]
  exact ⟨(D.actualMargin y.1 hB y.2 hT hl).1,
    sub_pos.mp (((D.sameSide y.1 hB).2.2 y.2 hT).mpr hl).1⟩

theorem same_box_original_heights_are_totally_geodesic_on_actual_side
    (D : H.OriginalOneSideCornerJetBox p) (x : SpaceModel) (hx : x ∈ D.physicalSpatialJetWindow) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let XP := fun y => z+D.frame (D.bPlus y,y)
    let XQ := fun y => z+D.frame (D.bMinus y,y)
    (∀ u v : SpaceModel, ∃ w, fderiv ℝ XP x w = immersionSecond G XP x u v) ∧
    (∀ u v : SpaceModel, ∃ w, fderiv ℝ XQ x w = immersionSecond G XQ x u v) := by
  dsimp only
  let z := extChartAt STModel p p
  let A := ((ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ).trans D.frame).toContinuousLinearMap
  have hA : Injective A := ((ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ).trans D.frame).injective
  let U := ball (0:SpaceModel) D.R ×ˢ Ioo (-D.d) D.d
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hW := D.physical_spatial_jet_window_actual_open
  have hAt (y : SpaceModel) (hy : y ∈ D.physicalSpatialJetWindow) :=
    D.physicalJet y (D.same_box_actual_positive_spatial_window_read y hy).1
      (sub_pos.mpr (D.same_box_actual_positive_spatial_window_read y hy).2)
  have hP : ContDiffOn ℝ ∞ D.bPlus D.physicalSpatialJetWindow :=
    fun y hy => (hAt y hy).1.contDiffWithinAt
  have hQ : ContDiffOn ℝ ∞ D.bMinus D.physicalSpatialJetWindow :=
    fun y hy => (hAt y hy).2.1.contDiffWithinAt
  obtain ⟨hR,hGap⟩ := D.same_box_actual_positive_spatial_window_read x hx
  obtain ⟨hHi,hLo,hMid⟩ := D.heights x hR
  exact H.actual_wedge_same_original_heights_totally_geodesic_at_gap p A hA z U hU
    D.physicalSpatialJetWindow hW D.bPlus D.bMinus x hx hP hQ hGap
    ⟨hLo.2,hLo.1⟩ ⟨hHi.2,hHi.1⟩ ⟨hMid.2,hMid.1⟩
    (fun _ hw => D.chart ⟨hw.2,hw.1⟩)
    (fun w hw => (D.actual (w.2,w.1) ⟨hw.2,hw.1⟩).1)
    (fun w hw => (D.actual (w.2,w.1) ⟨hw.2,hw.1⟩).2.1)
    (fun w hw => (D.actual (w.2,w.1) ⟨hw.2,hw.1⟩).2.2)
    (fun t u w ht hu hlt => D.vertical t u w ⟨ht.2,ht.1⟩ ⟨hu.2,hu.1⟩ hlt)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_actual_positive_spatial_window_read
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_original_heights_are_totally_geodesic_on_actual_side
