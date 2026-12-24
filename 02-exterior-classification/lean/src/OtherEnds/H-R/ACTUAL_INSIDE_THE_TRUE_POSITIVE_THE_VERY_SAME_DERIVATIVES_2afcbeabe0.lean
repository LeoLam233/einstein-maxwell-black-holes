import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_NULL_ON_SIDE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (x:SpaceModel) (hx:x∈D.physicalSpatialJetWindow):
    let e:=extChartAt STModel p
    let z:=e p
    (D.upperSpatialContinuation=ᶠ[𝓝 x] D.bPlus) ∧ (D.lowerSpatialContinuation=ᶠ[𝓝 x] D.bMinus) ∧
      x∈ball (0:SpaceModel) D.R ∧
      (z+D.frame (D.bPlus x,x))∈e.target ∧ (z+D.frame (D.bMinus x,x))∈e.target ∧
      e.symm (z+D.frame (D.bPlus x,x))∈H.HplusClosed ∧ e.symm (z+D.frame (D.bMinus x,x))∈H.HminusClosed:=by
  let R:=originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let A:=originalCornerVerticalAffine D.axis
  have vr(y:SpaceModel)(hy:y∈D.physicalSpatialJetWindow):D.upperSpatialContinuation y=D.bPlus y ∧ D.lowerSpatialContinuation y=D.bMinus y:=by
    obtain ⟨⟨_,u⟩,⟨_,l⟩⟩:=D.physical_spatial_jet_window_matches_both_original_jets y hy
    have up:D.upperSpatialContinuation y=D.bPlus (A (R y)):=congrArg Prod.fst u
    have lo:D.lowerSpatialContinuation y=D.bMinus (A (R y)):=congrArg Prod.fst l
    have r:A (R y)=y:=original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis y
    rw [r] at up lo
    exact ⟨up,lo⟩
  have room:∀ᶠ y in 𝓝 x,y∈D.physicalSpatialJetWindow:=D.physical_spatial_jet_window_actual_open.mem_nhds hx
  have val:∀ᶠ y in 𝓝 x,D.upperSpatialContinuation y=D.bPlus y ∧ D.lowerSpatialContinuation y=D.bMinus y:=room.mono vr
  let y:=R x
  have yy:y∈D.room∩originalWedgeEpigraph D.lip (ball (0:SpaceModel) D.v) D.top:=hx
  obtain ⟨_,yb,first,last⟩:=yy
  have ycl:=ball_subset_closedBall yb
  have yr:y.2∈Ioo (-D.top) D.top:=⟨(D.sameSide y.1 ycl).1.1.trans first,last⟩
  have xr:A y=x:=original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis x
  have diff:A y=y.2 • D.axis+y.1:=original_corner_vertical_affine_reads_actual_point D.axis y.1 y.2
  have xb:x∈ball (0:SpaceModel) D.R:=by
    rw [←xr,diff]
    exact (D.actualMargin y.1 ycl y.2 yr first).1
  obtain ⟨pu,pl,_⟩:=D.heights x xb
  exact ⟨val.mono (fun _ v=>v.1),val.mono (fun _ v=>v.2),xb,D.chart pu,D.chart pl,(D.actual _ pu).2.1.mpr rfl,(D.actual _ pl).2.2.mpr rfl⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points
