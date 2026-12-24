import TOD6_OTHER_END_ACTUAL_ON_THE_TRUE_ORIGINAL_NULL_GRAPH_THE_SPATIAL_PROJECTION_OF_ITS_RAISED_HEIGHT_GRADIENT_RECONSTRUCTS_THE_WHOLE_NONZERO_AMBIENT_GENERATOR_WITH_ITS_REAL_TANGENCY_R4
import TOD6_OTHER_END_ACTUAL_INSIDE_THE_TRUE_POSITIVE_SPATIAL_WINDOW_OF_A_SELECTED_CORNER_BOTH_SMOOTH_HEIGHTS_COINCIDE_AS_GERMS_WITH_THEIR_ORIGINAL_HORIZON_FACES_AND_HAVE_THE_VERY_SAME_DERIVATIVES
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.inside_its_actual_selected_open_side_both_physical_horizon_graphs_have_nonzero_null_axes_and_their_native_spatial_flows_have_the_exact_ambient_tangent
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (x:SpaceModel) (hx:x∈D.physicalSpatialJetWindow):
    ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),
      let y:=D.nativeCornerSheetEvent h x
      let K:=D.nativeCornerSheetNullAxis h x
      y∈(extChartAt STModel p).target ∧ K≠0 ∧ chartB (coordTensor H.g p) y K K=0 ∧
        fderiv ℝ (D.nativeCornerSheetEvent h) x (D.nativeSpatialNullAxis h x)=K:=by
  let R:=originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let A:=originalCornerVerticalAffine D.axis
  let z:=extChartAt STModel p p
  let G:=coordTensor H.g p
  have hr:A (R x)=x:=original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis x
  have win:R x∈D.room∩originalWedgeEpigraph D.lip (ball (0:SpaceModel) D.v) D.top:=hx
  obtain ⟨_,yb,yl,yt⟩:=win
  have data:=D.same_box_two_physical_heights_null_on_side (R x) ⟨ball_subset_closedBall yb,yl,yt⟩
  change (let a:=A (R x);let y:=z+D.frame (D.bPlus a,a);let k:=chartGradient G (normWedgeConormal D.frame D.bPlus a) y;chartB G y k k=0) ∧
      (let a:=A (R x);let y:=z+D.frame (D.bMinus a,a);let k:=chartGradient G (normWedgeConormal D.frame D.bMinus a) y;chartB G y k k=0) at data
  rw [hr] at data
  obtain ⟨up,lo,_,tu,tl,_,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points x hx
  obtain ⟨⟨du,_⟩,⟨dl,_⟩⟩:=D.physical_spatial_jet_window_matches_both_original_jets x hx
  have one(h g:SpaceModel→ℝ)(eq:h=ᶠ[𝓝 x] g)(dg:DifferentiableAt ℝ g x)(tg:z+D.frame (g x,x)∈(extChartAt STModel p).target)
      (nul:let y:=z+D.frame (g x,x);let k:=chartGradient G (normWedgeConormal D.frame g x) y;chartB G y k k=0):
      let y:=D.nativeCornerSheetEvent h x
      let K:=D.nativeCornerSheetNullAxis h x
      y∈(extChartAt STModel p).target ∧ K≠0 ∧ chartB G y K K=0 ∧ fderiv ℝ (D.nativeCornerSheetEvent h) x (D.nativeSpatialNullAxis h x)=K:=by
    let y:=D.nativeCornerSheetEvent h x
    let K:=D.nativeCornerSheetNullAxis h x
    have dh:DifferentiableAt ℝ h x:=dg.congr_of_eventuallyEq eq
    have ev:y=z+D.frame (g x,x):=congrArg (fun c:ℝ=>z+D.frame (c,x)) eq.self_of_nhds
    have same:(originalCornerAmbientConormal D.frame (fderiv ℝ h x):SpaceTimeModel→ℝ)=normWedgeConormal D.frame g x:=by
      funext a
      change (D.frame.symm a).1-fderiv ℝ h x (D.frame.symm a).2=(D.frame.symm a).1-fderiv ℝ g x (D.frame.symm a).2
      rw [eq.fderiv_eq]
    have id:K= -chartGradient G (normWedgeConormal D.frame g x) y:=(D.the_actual_native_sheet_field_defined_by_its_own_ambient_graph_height_is_exactly_the_metric_dual_of_that_same_graphs_written_conormal_at_every_smooth_graph_event h x dh).2.trans (congrArg (fun f:SpaceTimeModel→ℝ=> -chartGradient G f y) same)
    have kn:chartB G y K K=0:=by
      rw [id,ev]
      let k:=chartGradient G (normWedgeConormal D.frame g x) (z+D.frame (g x,x))
      let B:=chartB G (z+D.frame (g x,x))
      have shift:B (-k) (-k)=B k k:=calc
        B (-k) (-k) = -(B (-k) k) := map_neg (B (-k)) k
        _ = -((-B k) k) := congrArg (fun b:SpaceTimeModel→L[ℝ]ℝ => -(b k)) (map_neg B k)
        _ = B k k := neg_neg _
      exact shift.trans nul
    have reach:y∈(extChartAt STModel p).target:=ev.symm ▸ tg
    obtain ⟨ne,j⟩:=D.the_spatial_projection_of_the_actual_raised_sheet_normal_reconstructs_the_whole_original_nonzero_null_vector_by_the_graph_differential h x dh reach kn
    exact ⟨reach,ne,kn,j⟩
  intro h hh
  rcases (show h=D.upperSpatialContinuation ∨ h=D.lowerSpatialContinuation from by simpa only [mem_insert_iff,mem_singleton_iff] using hh) with rfl|rfl
  · exact one _ _ up du tu data.1
  · exact one _ _ lo dl tl data.2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.inside_its_actual_selected_open_side_both_physical_horizon_graphs_have_nonzero_null_axes_and_their_native_spatial_flows_have_the_exact_ambient_tangent
