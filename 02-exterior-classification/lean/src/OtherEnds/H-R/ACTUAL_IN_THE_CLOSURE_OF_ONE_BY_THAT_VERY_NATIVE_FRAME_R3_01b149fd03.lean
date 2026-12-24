import TOD6_OTHER_END_ACTUAL_AN_IDENTITY_OR_CLOSED_PHYSICAL_CONSTRAINT_VERIFIED_ON_ONE_SELECTED_OPEN_EXTERIOR_SIDE_HOLDS_ON_THE_CLOSURE_OF_THAT_SAME_SIDE_ON_ONE_FIXED_ORIGINAL_NEIGHBORHOOD_R3
import TOD6_OTHER_END_ACTUAL_NEAR_EACH_SELECTED_ORIGINAL_DOUBLE_HORIZON_CORNER_THE_ZERO_SET_OF_THE_REAL_CONTINUED_GAP_IS_EXACTLY_THE_SAME_ACTUAL_SPATIAL_LIP_WITH_ITS_OWN_TWO_DIMENSIONAL_LABEL_R2
import TOD6_OTHER_END_ACTUAL_INSIDE_THE_TRUE_POSITIVE_SPATIAL_WINDOW_OF_A_SELECTED_CORNER_BOTH_SMOOTH_HEIGHTS_COINCIDE_AS_GERMS_WITH_THEIR_ORIGINAL_HORIZON_FACES_AND_HAVE_THE_VERY_SAME_DERIVATIVES
import TOD6_OTHER_END_ACTUAL_EACH_SELECTED_ACTUAL_BIFURCATING_EDGE_HAS_AN_ANGULAR_KILLING_FLOW_THAT_PRESERVES_ITS_OWN_SMOOTH_METRIC_IN_BOTH_SLOTS_ON_A_FULL_TRUE_GERM_OF_LABELS_AND_STATIONARY_TIMES_R4
import TOD6_OTHER_END_ACTUAL_NEAR_A_SELECTED_ORIGINAL_CORNER_THE_POSITIVE_CONTINUED_GAP_IS_EXACTLY_THE_ORIGINAL_OPEN_SIDE_JET_WINDOW_IN_THE_SAME_PHYSICAL_SPATIAL_COORDINATES_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.every_double_horizon_point_in_the_closure_of_the_selected_side_is_the_actual_angular_lip_immersion_at_the_angle_read_from_its_original_native_coordinate
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (side:Set M)
    (sideRead:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2):
    let e:=extChartAt STModel p
    let z:=e p
    let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
    ∀ᶠ q in 𝓝 p, q∈closure side→q∈H.HplusClosed→q∈H.HminusClosed→
      let r:=D.frame.symm (e q-z)
      q=D.actualAngularLipImmersion (T.symm r.2).1:=by
  intro e z T
  let R:=fun q:M=>D.frame.symm (e q-z)
  let X:=fun q:M=>(R q).2
  let h:=D.upperSpatialContinuation
  let g:=D.lowerSpatialContinuation
  let v:=fun q:M=>(h (X q)-D.bPlus (X q),g (X q)-D.bMinus (X q))
  have r0:R p=0:=by change D.frame.symm (z-z)=0;rw [sub_self,map_zero]
  have x0:X p=0:=by change (R p).2=0;rw [r0];rfl
  have src:∀ᶠ q in 𝓝 p,q∈e.source:=(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
  have rc:∀ᶠ q in 𝓝 p,ContinuousAt R q:=by
    filter_upwards [src] with q w
    have ec:ContinuousAt e q:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds w)
    exact D.frame.symm.continuous.continuousAt.comp (ec.sub continuousAt_const)
  have rt:Tendsto R (𝓝 p) (𝓝 (0:ℝ×SpaceModel)):=by simpa only [r0] using rc.self_of_nhds.tendsto
  have xc:ContinuousAt X p:=rc.self_of_nhds.snd
  have xt:Tendsto X (𝓝 p) (𝓝 (0:SpaceModel)):=x0 ▸ xc.tendsto
  have sm:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ
  have reg:∀ᶠ q in 𝓝 p,ContinuousAt v q:=by
    filter_upwards [rc,xt.eventually sm] with q here physical
    have cp:ContinuousAt h (X q):=(physical D.upperSpatialContinuation (by simp)).1.continuousAt
    have cm:ContinuousAt g (X q):=(physical D.lowerSpatialContinuation (by simp)).1.continuousAt
    exact ((cp.comp here.snd).sub (D.bpLip.continuous.continuousAt.comp here.snd)).prodMk ((cm.comp here.snd).sub (D.bqLip.continuous.continuousAt.comp here.snd))
  have con:∀ᶠ q in 𝓝 p,ContinuousAt v q ∧ (q∈side→v q∈({(0,0)}:Set (ℝ×ℝ))):=by
    filter_upwards [reg,sideRead,xt.eventually D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner] with q qc sr gate
    refine ⟨qc,?_⟩
    intro hy
    obtain ⟨low,high⟩:=sr.mp hy
    have good:0<D.actualContinuationGap (X q):=sub_pos.mpr (low.trans high)
    obtain ⟨up,lo,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points (X q) (gate.mp good)
    change (D.upperSpatialContinuation (X q)-D.bPlus (X q),D.lowerSpatialContinuation (X q)-D.bMinus (X q))=(0,0)
    rw [up.self_of_nhds,lo.self_of_nhds,sub_self,sub_self]
  have ext:=a_continuous_physical_constraint_valid_in_one_selected_exterior_side_extends_to_the_actual_closure_of_that_same_side_on_one_unrestricted_neighboring_room p side v ({(0,0)}:Set (ℝ×ℝ)) isClosed_singleton con
  have zero:(0:ℝ×SpaceModel)∈Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R:=⟨⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩,mem_ball_self D.R_pos⟩
  have dom:=rt.eventually ((isOpen_Ioo.prod isOpen_ball).mem_nhds zero)
  filter_upwards [ext,dom,src,xt.eventually D.the_zero_set_of_its_actual_continued_gap_near_the_selected_corner_is_exactly_its_original_spatial_lip_with_the_very_same_transverse_label] with q match' wd source label
  intro bound hp hm
  have written:z+D.frame (R q)=e q:=by change z+D.frame (D.frame.symm (e q-z))=e q;rw [D.frame.apply_symm_apply];abel
  have point:e.symm (z+D.frame (R q))=q:=(congrArg e.symm written).trans (e.left_inv source)
  have both:=D.actual (R q) wd
  have t:(R q).1=D.bPlus (X q):=both.2.1.mp (point.symm ▸ hp)
  have u:(R q).1=D.bMinus (X q):=both.2.2.mp (point.symm ▸ hm)
  have values:v q=((0,0):ℝ×ℝ):=match' bound
  have p1:h (X q)=D.bPlus (X q):=sub_eq_zero.mp (congrArg Prod.fst values)
  have m1:g (X q)=D.bMinus (X q):=sub_eq_zero.mp (congrArg Prod.snd values)
  have zz:D.actualContinuationGap (X q)=0:=sub_eq_zero.mpr (p1.trans (t.symm.trans (u.trans m1.symm)))
  have lip:X q=D.spatialActualLip (T.symm (X q)).1:=label.mp zz
  let y:OriginalCornerTransversePlane D.axis:=(T.symm (X q)).1
  have tt:(R q).1=D.timeActualLip y:=by change (R q).1=D.bPlus (D.spatialActualLip y);exact t.trans (congrArg D.bPlus lip)
  have packet:R q=(D.timeActualLip y,D.spatialActualLip y):=Prod.ext tt lip
  change q=e.symm (z+D.frame (D.timeActualLip y,D.spatialActualLip y))
  exact point.symm.trans (congrArg (fun b:ℝ×SpaceModel=>e.symm (z+D.frame b)) packet)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.every_double_horizon_point_in_the_closure_of_the_selected_side_is_the_actual_angular_lip_immersion_at_the_angle_read_from_its_original_native_coordinate
