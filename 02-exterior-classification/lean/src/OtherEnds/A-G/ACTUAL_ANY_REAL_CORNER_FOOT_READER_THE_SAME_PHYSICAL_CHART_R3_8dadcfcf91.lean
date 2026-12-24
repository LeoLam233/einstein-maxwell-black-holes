import TOD6_OTHER_END_ACTUAL_SELECTED_SIDE_TRUE_HPLUS_HMINUS_NATIVE_GRAPHS_AND_NONNEGATIVE_GAP_R2
import TOD6_OTHER_END_ACTUAL_EACH_OF_THE_TWO_TRUE_NULL_FACES_AT_A_SELECTED_DOUBLE_HORIZON_EDGE_HAS_ONE_SMOOTH_SPACETIME_FLOW_CHART_AND_A_LEFT_INVERSE_READING_BOTH_THE_ACTUAL_CORNER_LABEL_AND_THE_EXACT_PHYSICAL_CLOCK_R5
import TOD6_OTHER_END_ACTUAL_NEAR_EACH_SELECTED_ORIGINAL_DOUBLE_HORIZON_CORNER_THE_ZERO_SET_OF_THE_REAL_CONTINUED_GAP_IS_EXACTLY_THE_SAME_ACTUAL_SPATIAL_LIP_WITH_ITS_OWN_TWO_DIMENSIONAL_LABEL_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.any_one_chosen_corner_foot_reader_recovers_all_nearby_events_on_its_true_selected_closed_horizon_with_its_own_nonnegative_clock_and_a_smooth_ambient_readout
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (upper:Bool) (side:Set M)
    (sideRead:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p;let z:=e p;let h:=if upper then D.upperSpatialContinuation else D.lowerSpatialContinuation
    let face:=if upper then H.HplusClosed else H.HminusClosed;let u:=fun w:SpaceTimeModel=>(D.frame.symm (w-z)).2
    ∀(J:V×ℝ→SpaceTimeModel)(R:SpaceModel→V×ℝ),R 0=0→
    (∀b:V×ℝ,J b=D.nativeCornerSheetEvent h (u (J b)))→
    (∀ᶠ w in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ R w ∧ u (J (R w))=w)→
    (∀ᶠ b in 𝓝 (0:V×ℝ),R (u (J b))=b ∧ (u (J b)∈D.physicalSpatialJetWindow ↔ 0<b.2))→
    (∀ᶠ y in 𝓝 (0:V),J (y,0)=z+D.frame (D.timeActualLip y,D.spatialActualLip y))→
    let L:=fun q:M=>R (u (e q));L p=0 ∧
      ∀ᶠ q in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,V×ℝ) ∞ L q ∧
       (q∈closure side→q∈face→e.symm (J (L q))=q ∧ 0≤(L q).2):=by
  intro V e z h face u J R r0 nat abi inv edge L
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  have uz:u z=0:=by change (D.frame.symm (z-z)).2=0;rw [sub_self,map_zero];rfl
  have lp:L p=0:=(congrArg R uz).trans r0
  have uc:ContDiff ℝ ∞ u:=by dsimp [u];fun_prop
  have ec:∀ᶠ q in 𝓝 p,ContMDiffAt STModel STModel ∞ e q:=by
    filter_upwards [(chartAt SpaceTimeModel p).open_source.mem_nhds (mem_chart_source SpaceTimeModel p)] with q sq
    exact (contMDiffOn_extChartAt (x:=p)).contMDiffAt ((chartAt SpaceTimeModel p).open_source.mem_nhds sq)
  let X:=u ∘ e
  have xc:∀ᶠ q in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,SpaceModel) ∞ X q:=by
    filter_upwards [ec] with q k
    exact (contMDiffAt_iff_contDiffAt.mpr uc.contDiffAt).comp q k
  have x0:X p=0:=uz
  have xt:Tendsto X (𝓝 p) (𝓝 (0:SpaceModel)):=by simpa only [x0] using xc.self_of_nhds.continuousAt.tendsto
  have rt:Tendsto R (𝓝 (0:SpaceModel)) (𝓝 (0:V×ℝ)):=by simpa only [r0] using abi.self_of_nhds.1.continuousAt.tendsto
  have ft:Tendsto (fun w:SpaceModel=>(T.symm w).1) (𝓝 0) (𝓝 (0:V)):=by
    have c:Continuous (fun w:SpaceModel=>(T.symm w).1):=continuous_fst.comp T.symm.continuous
    have at0:(T.symm (0:SpaceModel)).1=(0:V):=by rw [map_zero];rfl
    simpa only [at0] using c.tendsto 0
  have zero:Tendsto (fun y:V=>(y,(0:ℝ))) (𝓝 0) (𝓝 (0:V×ℝ)):=(continuous_id.prodMk continuous_const).tendsto (0:V)
  have lip:∀ᶠ y in 𝓝 (0:V),R (D.spatialActualLip y)=(y,0):=by
    filter_upwards [edge,zero.eventually inv] with y ey iy
    have xi:u (J (y,0))=D.spatialActualLip y:=by
      rw [ey];change (D.frame.symm ((z+D.frame (D.timeActualLip y,D.spatialActualLip y))-z)).2=_
      rw [add_sub_cancel_left,D.frame.symm_apply_apply]
    exact (congrArg R xi.symm).trans iy.1
  have raw:=D.every_true_future_or_past_horizon_point_in_the_same_selected_side_closure_lies_on_its_own_smooth_physical_sheet_event_at_the_written_spatial_coordinate_and_has_nonnegative_original_gap side sideRead
  have nonneg:=D.the_zero_set_of_its_actual_continued_gap_near_the_selected_corner_is_exactly_its_original_spatial_lip_with_the_very_same_transverse_label
  have gate:=D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
  refine ⟨lp,?_⟩
  filter_upwards [raw,xc,xt.eventually abi,xt.eventually (rt.eventually inv),xt.eventually nonneg,xt.eventually gate,xt.eventually (ft.eventually lip),(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source (I:=STModel) p)] with q phys cs im om zG gG lipR qs
  refine ⟨(contMDiffAt_iff_contDiffAt.mpr im.1).comp q cs,?_⟩
  intro chosen hitF
  obtain ⟨nn,up,down⟩:=phys chosen
  have native:e q=D.nativeCornerSheetEvent h (X q):=by
    cases upper <;> first | exact down.mp hitF | exact up.mp hitF
  have jr:J (L q)=D.nativeCornerSheetEvent h (X q):=(nat (L q)).trans (congrArg (D.nativeCornerSheetEvent h) im.2)
  refine ⟨(congrArg e.symm (jr.trans native.symm)).trans (e.left_inv qs),?_⟩
  rcases eq_or_lt_of_le nn with ez|pt
  · have a:(X q)=D.spatialActualLip (T.symm (X q)).1:=zG.mp ez.symm
    have b:L q=((T.symm (X q)).1,0):=(congrArg R a).trans lipR
    rw [b]
  · have w:u (J (L q))∈D.physicalSpatialJetWindow:=im.2.symm ▸ (gG.mp pt)
    exact (om.2.mp w).le
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.any_one_chosen_corner_foot_reader_recovers_all_nearby_events_on_its_true_selected_closed_horizon_with_its_own_nonnegative_clock_and_a_smooth_ambient_readout
