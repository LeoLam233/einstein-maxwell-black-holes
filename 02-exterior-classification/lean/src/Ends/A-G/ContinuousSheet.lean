import C30RSeatEndsObserverClock
import C30RSeatEndsTransferLocal
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The original section itself gives normalized affine position and velocity
JOINTLY CONTINUOUS IN ALL TIMES AND ANGLES on every compact invariant pure
part of the original mixed edge. There is no ambient affine completeness
assumption or incoming continuous mark, receipt, or cocycle. -/
theorem the_same_original_R20_section_has_one_all_time_jointly_continuous_affine_clock_on_every_compact_invariant_ordinary_angle_subset
    {H:ClassificationInput (M:=M) (S:=S)}(S₁:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf S₁.sectionSet
    ∃(F:ℝ→E→E)(v:E→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark E v ∧ Continuous (fun z:ℝ×E=>F z.1 z.2) ∧
     (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
     ∀up:Bool,let Q:=if up then H else H.horizonTimeReverse
      ∃W:(p:M)→TVec p,(∀x:E,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
       (∀p:M,∀z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) z) ∧
       ∀C:Set E,IsCompact C→∀fixed:∀s (x:C),F s x.val∈C,
        (∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus))→
        let P:=fun (s:ℝ)(x:C)=>(⟨F s x.val,fixed s x⟩:C)
        let L:=fun x:C=>(x.val.val.point,horizonObserverNormalize (Q.g x.val.val.point) (v x.val).2.2 (W x.val.val.point))
        ∃d:ℝ→C→ℝ×ℝ,Continuous (fun z:ℝ×C=>d z.1 z.2) ∧
         (∀s y,let w:=H.stationaryPhase s (L (P (-s) y)); ActualAffineRead H (L y) w (d s y) ∧ ∀a,ActualAffineRead H (L y) w a→a=d s y) ∧
         (∀y,d 0 y=(0,1)) ∧ (∀s t y,d (s+t) (P (s+t) y)=affinePairComposition (d s (P s (P t y))) (d t (P t y))) ∧
         ∃A>0,∀s t:ℝ,A≤(if up then t-s else s-t)→∀y:C,(d s y).1<(d t y).1:=by
  classical
  intro E
  obtain ⟨F,fc,zf,gf,routes,obs⟩:=the_original_R20_angle_recipient_and_the_global_physical_observer_give_one_smooth_actual_affine_receipt_in_every_true_ordinary_chart S₁
  obtain ⟨v,mv,vl⟩:=H.the_whole_actual_finite_edge_owns_a_single_intrinsic_signed_mark_and_reads_ordinary_nonreturn_and_both_double_feet_from_the_true_terminal_selected_side_at_each_given_label S₁.sectionSet S₁.acausal
  refine ⟨F,v,mv,fc,zf,gf,?_⟩
  intro up Q
  obtain ⟨W,wt,ws,localReceipt⟩:=obs up
  refine ⟨W,wt,ws,?_⟩
  intro C compact fixed ord P L
  obtain ⟨d,actual,zero,law,loc,advance⟩:=
    the_normalized_physical_drifts_on_every_original_compact_invariant_ordinary_region_give_one_measured_cocycle S₁ F fc zf gf v mv (routes v mv) C compact fixed up ord W wt
  have pc:Continuous (fun z:ℝ×C=>P z.1 z.2):=(fc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  let B:=fun (t:ℝ)(y:C)=>d t (P t y)
  have localB(x:C):∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),x),ContinuousAt (fun w:ℝ×C=>B w.1 w.2) z:=by
    obtain ⟨A,O,N,oo,no,i,c,cz,center,R,_,rd,a,smooth,raw⟩:=localReceipt v mv x.val (ord x.val x.property)
    apply measured_time_germs_on_one_true_open_angle_chart_restrict_to_neighborhoodwise_continuity_on_any_angular_subset C x O N no i c cz center R rd up (fun w:ℝ×C=>B w.1 w.2) (fun z=>reverseRead (a z))
    · have near:∀ᶠ z in 𝓝 (0:ℝ×(ℝ×ℝ)),ContinuousAt a z:=by
        have small:ContDiffAt ℝ 1 a 0:=smooth.of_le (by simp)
        exact (small.eventually (by simp)).mono (fun _ h=>h.continuousAt)
      filter_upwards [near,raw] with z c h
      exact (c.fst.neg.mul c.snd).prodMk (c.snd.inv₀ h.2.2.1.ne')
    · filter_upwards [raw] with z h
      intro y whereY
      let s:=orientedStationaryTime up z.1
      have pay:ActualAffineRead Q (Q.stationaryPhase z.1 (L y)) (L (P s y)) (a z):=by
        have real:=h.2
        change ActualAffineRead Q (Q.stationaryPhase z.1 (y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (v y.val).2.2 (W y.val.val.point))) ((F s y.val).val.point,horizonObserverNormalize (Q.g (F s y.val).val.point) (v (F s y.val)).2.2 (W (F s y.val).val.point)) (a z)
        rw [whereY];exact real
      exact (loc z.1 y (a z) pay).symm
  have bc:Continuous (fun z:ℝ×C=>B z.1 z.2):=
    original_affine_cocycle_on_a_compact_angular_set_is_continuous_for_every_real_time_from_real_local_continuous_affine_receipts P pc B (fun s y=>(actual s (P s y)).1.2.1.ne') law localB
  have reverse:Continuous (fun z:ℝ×C=>(z.1,P (-z.1) z.2)):=continuous_fst.prodMk (pc.comp (continuous_fst.neg.prodMk continuous_snd))
  refine ⟨d,?_,actual,zero,law,advance⟩
  change Continuous (fun z:ℝ×C=>d z.1 z.2)
  have cancel(t:ℝ)(y:C):P t (P (-t) y)=y:=Subtype.ext (by change F t (F (-t) y.val)=y.val;rw [←gf,add_neg_cancel,zf])
  have direct:Continuous (fun z:ℝ×C=>d z.1 (P z.1 (P (-z.1) z.2))):=bc.comp reverse
  simpa only [cancel] using direct
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_R20_section_has_one_all_time_jointly_continuous_affine_clock_on_every_compact_invariant_ordinary_angle_subset
