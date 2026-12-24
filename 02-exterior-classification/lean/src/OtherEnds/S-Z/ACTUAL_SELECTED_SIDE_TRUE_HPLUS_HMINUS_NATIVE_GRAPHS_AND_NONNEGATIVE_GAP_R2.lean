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

theorem ClassificationInput.OriginalOneSideCornerJetBox.every_true_future_or_past_horizon_point_in_the_same_selected_side_closure_lies_on_its_own_smooth_physical_sheet_event_at_the_written_spatial_coordinate_and_has_nonnegative_original_gap
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (side:Set M)
    (sideRead:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2):
    let e:=extChartAt STModel p
    let z:=e p
    ∀ᶠ q in 𝓝 p, q∈closure side→
      let r:=D.frame.symm (e q-z)
      0≤D.actualContinuationGap r.2 ∧
      (q∈H.HplusClosed↔e q=D.nativeCornerSheetEvent D.upperSpatialContinuation r.2) ∧
      (q∈H.HminusClosed↔e q=D.nativeCornerSheetEvent D.lowerSpatialContinuation r.2):=by
  intro e z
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
  let gap:=fun q:M=>D.actualContinuationGap (X q)
  have gapok:∀ᶠ q in 𝓝 p,ContinuousAt gap q ∧ (q∈side→gap q∈Ici (0:ℝ)):=by
    filter_upwards [rc,xt.eventually sm,sideRead] with q eq sr read
    have ch:ContinuousAt h (X q):=(sr D.upperSpatialContinuation (by simp)).1.continuousAt
    have cg:ContinuousAt g (X q):=(sr D.lowerSpatialContinuation (by simp)).1.continuousAt
    refine ⟨(ch.comp eq.snd).sub (cg.comp eq.snd),?_⟩
    intro yes
    obtain ⟨lc,uc⟩:=read.mp yes
    exact sub_nonneg.mpr (lc.trans uc).le
  have gg:=a_continuous_physical_constraint_valid_in_one_selected_exterior_side_extends_to_the_actual_closure_of_that_same_side_on_one_unrestricted_neighboring_room p side gap (Ici (0:ℝ)) isClosed_Ici gapok
  filter_upwards [ext,dom,src,gg] with q match' wd source nonneg
  intro bound
  have written:z+D.frame (R q)=e q:=by change z+D.frame (D.frame.symm (e q-z))=e q;rw [D.frame.apply_symm_apply];abel
  have point:e.symm (z+D.frame (R q))=q:=(congrArg e.symm written).trans (e.left_inv source)
  have both:=D.actual (R q) wd
  have values:v q=((0,0):ℝ×ℝ):=match' bound
  have p1:h (X q)=D.bPlus (X q):=sub_eq_zero.mp (congrArg Prod.fst values)
  have m1:g (X q)=D.bMinus (X q):=sub_eq_zero.mp (congrArg Prod.snd values)
  have det(f:SpaceModel→ℝ): (e q=D.nativeCornerSheetEvent f (X q)) ↔ (R q).1=f (X q):=by
    constructor
    · intro hx
      have back:=congrArg (fun w:SpaceTimeModel=>(D.frame.symm (w-z)).1) hx
      change (R q).1=(D.frame.symm ((z+D.frame (f (X q),X q))-z)).1 at back
      rw [add_sub_cancel_left,D.frame.symm_apply_apply] at back;exact back
    · intro hx
      have vec:R q=(f (X q),X q):=Prod.ext hx rfl
      change e q=z+D.frame (f (X q),X q)
      rw [←vec];exact written.symm
  have upper:(q∈H.HplusClosed) ↔ (R q).1=D.bPlus (X q):=by
    have half:e.symm (z+D.frame (R q))∈H.HplusClosed ↔ (R q).1=D.bPlus (X q):=both.2.1
    rw [point] at half;exact half
  have lower:(q∈H.HminusClosed) ↔ (R q).1=D.bMinus (X q):=by
    have half:e.symm (z+D.frame (R q))∈H.HminusClosed ↔ (R q).1=D.bMinus (X q):=both.2.2
    rw [point] at half;exact half
  refine ⟨nonneg bound,?_,?_⟩
  · change (q∈H.HplusClosed ↔ e q=D.nativeCornerSheetEvent h (X q))
    rw [det h,p1];exact upper
  · change (q∈H.HminusClosed ↔ e q=D.nativeCornerSheetEvent g (X q))
    rw [det g,m1];exact lower

end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.every_true_future_or_past_horizon_point_in_the_same_selected_side_closure_lies_on_its_own_smooth_physical_sheet_event_at_the_written_spatial_coordinate_and_has_nonnegative_original_gap
