import C30RSeatEndsClosedSegment
import C30RSeatEndsSingleRayLabel
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SELECTED_DOUBLE_EDGE_OF_AN_ACAUSAL_SMOOTHED_SECTION_ADMITS_NO_POSITIVE_FUTURE_OR_PAST_GENERATOR_RETURN_TO_ITS_CLOSURE_EVEN_FOR_IDENTICAL_PROJECTED_EVENTS_R11
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
private def upperK {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) : SpaceTimeModel :=
  chartBackward p p (-(chartGradient (coordTensor H.g p) (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) (extChartAt STModel p p)))
private def lowerK {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) : SpaceTimeModel :=
  chartBackward p p (chartGradient (coordTensor H.g p) (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) (extChartAt STModel p p))

private theorem compare_the_original_corner_segment
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p) (side K:Set M)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (own:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side↔D.lowerSpatialContinuation r.2<r.1∧r.1<D.upperSpatialContinuation r.2)
    (C:Set H.outside)(ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (old:∀ᶠ q in 𝓝 p,q∈K→q∈side→q∈Subtype.val '' C)
    (ρ:M→ℝ)(sm:ContMDiffAt STModel RModel ∞ ρ p)(zero:ρ p=0)(eq:∀ᶠ q in 𝓝 p,ρ q=0↔q∈K)
    (sign:∀v:TVec p,FutureCausal H.g H.timeDirection p v→(0:ℝ)<mfderiv STModel RModel ρ p v)
    (b:Bool)(γ:ℝ→M)(g0:γ 0=p)(con:ContinuousOn γ (Icc (0:ℝ) 1))
    (a:ℝ)(ap:0<a)(vel:velocity γ 0=a • (if b then upperK D else lowerK D))
    (seg:∀u∈Icc (0:ℝ) 1, MDifferentiableAt RModel STModel γ u ∧
        if b then FutureCausal H.g H.timeDirection (γ u) (velocity γ u) else FutureCausal H.g H.timeDirection (γ u) (-velocity γ u)) :
    γ 1∉closure (Subtype.val '' C) := by
  subst p
  have reg:MDifferentiableAt RModel STModel γ 0:=(seg 0 ⟨le_rfl,zero_le_one⟩).1
  apply D.no_actual_nontrivial_future_or_past_generator_starting_on_the_true_smoothed_double_edge_of_the_selected_finite_section_can_return_to_its_ambient_acausal_closure_even_at_the_same_event C ac γ future side K own old ρ sm zero eq sign reg con
  cases b
  · exact Or.inr ⟨⟨a,ap,vel⟩,fun u hu=>seg u (Ioo_subset_Icc_self hu)⟩
  · exact Or.inl ⟨⟨a,ap,vel⟩,fun u hu=>seg u (Ioo_subset_Icc_self hu)⟩

/-- For every genuine corner registration belonging to this R20 cut, on
BOTH true axes, the entire positive attained ray misses the ambient closure
of the *same* section. This is stronger than merely missing double points. -/
theorem on_both_actual_axes_of_every_registered_original_double_label_no_positive_flight_can_return_to_the_cut_closure
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(A:H.ActualDoubleAxisMark l.val)(b:Bool)
    (s:ℝ)(hs:s∈H.originalCenteredAffineDomain (A.phase b))(sp:0<s) :
    (H.originalCenteredAffinePhase (A.phase b) s).1∉closure ((Subtype.val:H.outside→M) '' R.sectionSet) := by
  let p:=l.val.point
  obtain ⟨_,_,_,raw⟩:=R.mixed
  obtain ⟨t,y,D,V,U,_,_,germ,openU,inU,_,old,_⟩:=raw l
  let K:Set M:={w|∃v:SpaceModel,(D.height v,v)∈D.F.source ∧ D.F (D.height v,v)=(extChartAt STModel D.m) w}
  have vr:∀ᶠ w in 𝓝[A.side] p,w∈V:=by rw [←A.germ,germ];exact self_mem_nhdsWithin
  have inside:∀ᶠ w in 𝓝 p,w∈K→w∈A.side→w∈(Subtype.val:H.outside→M) '' R.sectionSet:=by
    filter_upwards [eventually_nhdsWithin_iff.mp vr,openU.mem_nhds inU,D.zero_germ] with w vw wu zw
    intro kw sw
    let i:H.outside:=⟨w,A.inside sw⟩
    exact ⟨i,(old i ⟨wu,vw sw⟩).mpr (zw.mpr kw),rfl⟩
  have col:(A.phase b).2=(if b then upperK A.room else lowerK A.room):=by
    cases b
    · change (A.foot false).trueOutgoingClockColumn=lowerK A.room
      have e:=A.column false
      change (A.foot false).trueOutgoingClockColumn=chartBackward _ _ (-(-(chartGradient _ _ _))) at e
      simpa only [lowerK,neg_neg] using e
    · exact A.column true
  obtain ⟨kn,ln,kf,lf,_⟩:=A.room.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
  have en:H.flightEnergy (A.phase b)=0:=by
    change H.g p (A.phase b).2 (A.phase b).2=0
    rw [col];cases b
    · exact ln
    · exact kn
  have orient:if b then H.flightDirection (A.phase b)<0 else 0<H.flightDirection (A.phase b):=by
    cases b
    · change 0<H.g p (A.phase false).2 (H.timeDirection p)
      rw [col]
      let v:TVec p:=lowerK A.room
      change 0<H.g p v (H.timeDirection p)
      have h:H.g p (-v) (H.timeDirection p)<0:=lf.2
      simpa only [map_neg,neg_apply,neg_lt_zero] using h
    · change H.g p (A.phase true).2 (H.timeDirection p)<0
      rw [col];exact kf.2
  obtain ⟨γ,g0,g1,cc,v0,sg⟩:=actual_closed_null_segment_from_either_outgoing_mark H (A.phase b) b en orient s hs sp
  have forbidden:=compare_the_original_corner_segment A.room A.side K A.orientation A.sideRead R.sectionSet R.acausal inside D.rho D.rho_smooth D.rho_zero D.zero_germ D.future_sign b γ g0 cc s sp (v0.trans (congrArg (fun v:SpaceTimeModel=>s • v) col)) sg
  rwa [g1] at forbidden
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_both_actual_axes_of_every_registered_original_double_label_no_positive_flight_can_return_to_the_cut_closure
