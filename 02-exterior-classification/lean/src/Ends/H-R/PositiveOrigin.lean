import C30RSeatEndsMixedGlobal
import C30RSeatEndsAffineUniqueness
import TOD6_OTHER_END_ACTUAL_C30R_THE_COMMON_TRUE_STATIONARY_RETURN_STRICTLY_EXPANDS_ITS_OUTGOING_AFFINE_AXIS_WHEN_THAT_AXIS_CONTAINS_AN_ORDINARY_FINITE_EDGE_OF_THE_SAME_ACTUAL_ACAUSAL_SECTION_FOR_EITHER_ORIENTATION_R4
import TOD6_OTHER_END_ACTUAL_C30R_ONCE_A_TRUE_PHYSICAL_CAUSAL_TAIL_IS_VISIBLE_FROM_THE_ORIGINAL_END_IT_CANNOT_REACH_THE_ASSIGNED_OPPOSITE_CLOSED_HORIZON_EVEN_WITH_NO_HORIZON_MEMBERSHIP_CONDITION_R2
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem actual_double_axis_true_signed_initial_orientation {H:ClassificationInput (M:=M) (S:=S)}
    {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(A:H.ActualDoubleAxisMark o)(b:Bool) :
    H.flightEnergy (A.phase b)=0 ∧ (if b then H.flightDirection (A.phase b)<0 else 0<H.flightDirection (A.phase b)) := by
  have q:=A.either_actual_outgoing_axis_owns_its_fixed_physical_null_time_orientation_at_every_signed_flight_of_its_entire_true_maximal_ray b (A.phase b) (H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _)
  cases b
  · refine ⟨q.1,?_⟩
    have h:=q.2
    change H.g o.point (A.phase false).2 (-H.timeDirection o.point)<0 at h
    change 0<H.g o.point (A.phase false).2 (H.timeDirection o.point)
    simpa only [map_neg,neg_lt_zero] using h
  · exact q

/-- An ordinary visible event on a native signed maximal ray issued from
a genuine double origin lies at STRICTLY positive affine time. Negative
time would carry a visible causal tail to the opposite closed horizon. -/
theorem the_physical_signed_affine_read_from_a_genuine_bifurcation_origin_to_its_ordinary_sheet_is_strictly_positive
    {H:ClassificationInput (M:=M) (S:=S)}
    {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(db:o.point∈H.HplusClosed∩H.HminusClosed)
    (A:H.ActualDoubleAxisMark o)(b:Bool)(r:ℝ)(hr:r∈H.originalCenteredAffineDomain (A.phase b))
    (vis:(H.originalCenteredAffinePhase (A.phase b) r).1∈(if b then H.Hplus else H.Hminus)) : 0<r := by
  let z:=A.phase b
  let q:=fun t:ℝ=>(H.originalCenteredAffinePhase z t).1
  have forward:=actual_double_axis_true_signed_initial_orientation A b
  obtain ⟨zero,at0⟩:=true_zero_read H z
  have stem:q 0=o.point:=congrArg Prod.fst at0
  obtain ⟨plus,minus⟩:=H.an_actual_causal_tail_visible_from_the_original_end_cannot_meet_the_opposite_closed_horizon_in_its_respective_direction
  by_contra! nonpos
  have tail:if b then CausalReach H.g H.timeDirection (q r) (q 0) else CausalReach H.g H.timeDirection (q 0) (q r):=by
    rcases nonpos.lt_or_eq with neg|e
    · exact H.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events z b forward.1 forward.2 r hr 0 zero neg
    · rw [e];split <;> exact Relation.ReflTransGen.refl
  rw [stem] at tail
  cases b
  · exact (minus vis.2 tail) db.1
  · exact (plus vis.2 tail) db.2

/-- The actual measured multiplier of ANY positive stationary return of
an actual separated origin carrying an R20 ordinary edge event exceeds one.
The return time is not asserted to exist on a nonperiodic component; no
affine sign, expansion, gauge, or drift is supplied as a hypothesis. -/
theorem every_positive_stationary_return_at_an_actual_double_origin_carrying_an_ordinary_R20_label_has_strictly_positive_physical_boost_exponent
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (x:edgeOf R.sectionSet)(ord:x.val.point∉H.HplusClosed∩H.HminusClosed)
    (o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (origin:H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o) :
    let b:=(k x).1
    ∃(A:H.ActualDoubleAxisMark o)(r d:ℝ),0<r ∧ r∈H.originalCenteredAffineDomain (A.phase b) ∧ 0<d ∧
      H.originalCenteredAffinePhase (A.phase b) r=phaseScale d (k x).2 ∧
      ∀T:ℝ,0<T→H.actualSeparatedStationaryHomeomorph (if b then T else -T) o=o →
        ∃a:ℝ,1<a ∧ 0<Real.log a/T ∧ H.stationaryPhase (if b then T else -T) (A.phase b)=phaseScale a (A.phase b) := by
  intro b
  obtain ⟨db,A,hit⟩:=origin
  obtain ⟨r,hr,d,dp,rd⟩:=hit
  have point:(H.originalCenteredAffinePhase (A.phase b) r).1=x.val.point:=(show (H.originalCenteredAffinePhase (A.phase b) r).1=(phaseScale d (k x).2).1 from congrArg Prod.fst rd).trans (mk x).1
  have ordinary:x.val.point∈(if b then H.Hplus else H.Hminus):=by
    have entry:=(mk x).2.2.2 ord
    cases h:b
    · have sign:(k x).1=false:=h
      rw [sign] at entry
      exact ⟨H.horizonTimeReverse_future_horizon ▸ entry.1.1,H.horizonTimeReverse_chronoFuture ▸ entry.1.2⟩
    · have sign:(k x).1=true:=h
      rw [sign] at entry;exact entry.1
  have there:(H.originalCenteredAffinePhase (A.phase b) r).1∈(if b then H.Hplus else H.Hminus):=point.symm ▸ ordinary
  have rp:=the_physical_signed_affine_read_from_a_genuine_bifurcation_origin_to_its_ordinary_sheet_is_strictly_positive db A b r hr there
  refine ⟨A,r,d,rp,hr,dp,rd,?_⟩
  intro T Tp fixed
  let s:=if b then T else -T
  have comp(m)(e:H.actualSeparatedStationaryHomeomorph s o=m)(B:H.ActualDoubleAxisMark m):
      ∃a>0,H.stationaryPhase s (A.phase b)=phaseScale a (B.phase b):=by
    subst m
    exact (ActualDoubleAxisMark.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label o s b A B).1
  obtain ⟨a,ap,ret⟩:=comp o fixed A
  obtain ⟨p,pc⟩:=R.nonempty
  have eq:=actual_double_axis_true_signed_initial_orientation A b
  have cl:x.val.point∈closure ((Subtype.val:H.outside→M) '' R.sectionSet):=H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet x.val x.property.1
  have onCut:(H.originalCenteredAffinePhase (A.phase b) r).1∈closure ((Subtype.val:H.outside→M) '' R.sectionSet):=by rw [point];exact cl
  have pos:=H.a_true_positive_period_at_an_actual_bifurcation_origin_has_strict_expansion_on_every_component_meeting_a_genuine_ordinary_cut_point_from_either_horizon_with_no_assumed_drift R.sectionSet p pc R.acausal (A.phase b) b T a r Tp ap hr rp.le eq.1 eq.2 ret onCut there
  exact ⟨a,pos,div_pos (Real.log_pos pos) Tp,ret⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_positive_stationary_return_at_an_actual_double_origin_carrying_an_ordinary_R20_label_has_strictly_positive_physical_boost_exponent
