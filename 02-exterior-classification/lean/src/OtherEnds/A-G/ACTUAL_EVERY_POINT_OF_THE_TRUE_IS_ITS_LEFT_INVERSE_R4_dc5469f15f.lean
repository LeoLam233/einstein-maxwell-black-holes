import TOD6_OTHER_END_ACTUAL_AN_IDENTITY_OR_CLOSED_PHYSICAL_CONSTRAINT_VERIFIED_ON_ONE_SELECTED_OPEN_EXTERIOR_SIDE_HOLDS_ON_THE_CLOSURE_OF_THAT_SAME_SIDE_ON_ONE_FIXED_ORIGINAL_NEIGHBORHOOD_R3
import TOD6_OTHER_END_ACTUAL_IN_THE_CLOSURE_OF_ONE_ORIGINAL_SELECTED_DOUBLE_HORIZON_SIDE_THE_TWO_TRUE_PHYSICAL_HORIZON_EQUATIONS_DETERMINE_PRECISELY_THE_ACTUAL_CORNER_ANGLE_READ_BY_THAT_VERY_NATIVE_FRAME_R3
import TOD6_OTHER_END_ACTUAL_STRICT_GAP_IN_THE_REAL_SELECTED_CORNER_SEPARATES_THE_TWO_ACTUAL_SPACETIME_GRAPH_EVENTS_INTO_THE_TWO_OPPOSITE_ORDINARY_FACES_BEFORE_THEIR_COMMON_FOOT_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.each_point_of_its_real_common_lip_belongs_to_the_closure_of_the_same_selected_side_and_to_both_original_horizons_and_its_native_angle_reads_back_exactly
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (side:Set M)
    (sideRead:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2):
    let e:=extChartAt STModel p
    let z:=e p
    let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),let q:=D.actualAngularLipImmersion y
      q∈closure side ∧ q∈H.HplusClosed ∧ q∈H.HminusClosed ∧ (T.symm (D.frame.symm (e q-z)).2).1=y:=by
  intro e z T
  let W:=D.physicalSpatialJetWindow
  let u:=fun x:SpaceModel=>(D.bMinus x+D.bPlus x)/2
  let F:=fun x:SpaceModel=>z+D.frame (u x,x)
  let Q:=e.symm ∘ F
  have uc:Continuous u:=(D.bqLip.continuous.add D.bpLip.continuous).div_const (2:ℝ)
  have fc:Continuous F:=continuous_const.add (D.frame.continuous.comp (uc.prodMk continuous_id))
  have f0:F 0=z:=by change z+D.frame ((D.bMinus 0+D.bPlus 0)/2,0)=z;rw [D.hp0,D.hq0];simp
  have tg:z∈e.target:=e.map_source (mem_extChartAt_source p)
  have inv:ContinuousAt e.symm z:=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds tg)
  have tF:Tendsto F (𝓝 (0:SpaceModel)) (𝓝 z):=by simpa only [f0] using fc.tendsto (0:SpaceModel)
  have inv0:e.symm z=p:=e.left_inv (mem_extChartAt_source p)
  have tQ:Tendsto Q (𝓝 (0:SpaceModel)) (𝓝 p):=by simpa only [Q,inv0] using inv.tendsto.comp tF
  have targets:=tF.eventually ((isOpen_extChartAt_target p).mem_nhds tg)
  have r:∀ᶠ x in 𝓝 (0:SpaceModel),ContinuousAt Q x ∧ (x∈W→Q x∈closure side):=by
    filter_upwards [targets,tQ.eventually sideRead,D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner] with x inside mark gate
    have ci:ContinuousAt e.symm (F x):=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds inside)
    refine ⟨ci.comp fc.continuousAt,?_⟩
    intro w
    have pos:0<D.actualContinuationGap x:=gate.mpr w
    obtain ⟨up,lo,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points x w
    have h:D.lowerSpatialContinuation x<D.upperSpatialContinuation x:=sub_pos.mp pos
    have ru:D.frame.symm (e (Q x)-z)=(u x,x):=by
      change D.frame.symm (e (e.symm (F x))-z)=_
      rw [e.right_inv inside];change D.frame.symm ((z+D.frame (u x,x))-z)=_
      rw [add_sub_cancel_left,D.frame.symm_apply_apply]
    apply subset_closure (mark.mpr ?_)
    change D.lowerSpatialContinuation (D.frame.symm (e (Q x)-z)).2 < (D.frame.symm (e (Q x)-z)).1 ∧ (D.frame.symm (e (Q x)-z)).1<D.upperSpatialContinuation (D.frame.symm (e (Q x)-z)).2
    rw [ru];dsimp [u];rw [←up.self_of_nhds,←lo.self_of_nhds];constructor <;> linarith
  have cl:=a_continuous_physical_constraint_valid_in_one_selected_exterior_side_extends_to_the_actual_closure_of_that_same_side_on_one_unrestricted_neighboring_room (0:SpaceModel) W Q (closure side) isClosed_closure r
  let V:=OriginalCornerTransversePlane D.axis
  let L:=D.spatialActualLip
  have l0:L 0=0:=D.spatialActualLip_zero
  have lt:Tendsto L (𝓝 (0:V)) (𝓝 (0:SpaceModel)):=by simpa only [L,D.spatialActualLip_zero] using D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds.1.continuousAt.tendsto
  have axis:Tendsto (fun y:V=>(y:SpaceModel)) (𝓝 (0:V)) (𝓝 (0:SpaceModel)):=V.subtypeL.continuous.tendsto _
  filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center,lt.eventually cl,lt.eventually (ball_mem_nhds (0:SpaceModel) D.R_pos),axis.eventually (ball_mem_nhds (0:SpaceModel) D.v_pos)] with y lip ext small ysmall
  have eq:D.bPlus (L y)=D.bMinus (L y):=sub_eq_zero.mp (D.sameSide (y:SpaceModel) (ball_subset_closedBall ysmall)).2.1
  have avg:u (L y)=D.timeActualLip y:=by change (D.bMinus (L y)+D.bPlus (L y))/2=D.bPlus (L y);rw [←eq];ring
  have comp:Q (L y)=D.actualAngularLipImmersion y:=congrArg (fun t:ℝ=>e.symm (z+D.frame (t,L y))) avg
  obtain ⟨place,_,_⟩:=D.heights (L y) small
  have sidePair:=D.actual (D.timeActualLip y,L y) place
  have inChart:z+D.frame (D.timeActualLip y,L y)∈e.target:=D.chart place
  have read:D.frame.symm (e (D.actualAngularLipImmersion y)-z)=(D.timeActualLip y,L y):=by
    change D.frame.symm (e (e.symm (z+D.frame (D.timeActualLip y,L y)))-z)=_
    rw [e.right_inv inChart,add_sub_cancel_left,D.frame.symm_apply_apply]
  have axisRead:(T.symm (L y)).1=y:=by
    have g:T (y,D.lip (y:SpaceModel))=L y:=by change (y:SpaceModel)+D.lip (y:SpaceModel) • D.axis=D.lip (y:SpaceModel) • D.axis+(y:SpaceModel);abel
    rw [←g,T.symm_apply_apply]
  refine ⟨comp ▸ ext lip.2.2.1,sidePair.2.1.mpr rfl,sidePair.2.2.mpr eq,?_⟩
  rw [read];exact axisRead
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.each_point_of_its_real_common_lip_belongs_to_the_closure_of_the_same_selected_side_and_to_both_original_horizons_and_its_native_angle_reads_back_exactly
