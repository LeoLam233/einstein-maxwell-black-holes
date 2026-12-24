import C30RSeatEndsPositiveOrigin
import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
import TOD6_ACTUAL_TIME_REVERSE_CLASSIFICATION_INPUT_R7
import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_MOVING_CORNER_MARKS_OWN_THE_NORMALIZED_POSITIVE_HALF_PAIR_AND_RECIPROCAL_TRUE_STATIONARY_TRANSPORT_FOR_ANY_POSITIVE_OUTGOING_GAUGES_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem actual_null_unit_flight_with_true_future_terminal_velocity
    (H:ClassificationInput (M:=M) (S:=S)){u v:M×SpaceTimeModel}(f:H.Flight 1 u v)
    (en:H.flightEnergy v=0)(dir:H.flightDirection v<0):
    CausalReach H.g H.timeDirection u.1 v.1:=by
  obtain ⟨hs,c,z,o,flow⟩:=f
  have future:=future_null_on_flight flow hs (o.symm ▸ en) (o.symm ▸ dir)
  refine Relation.ReflTransGen.single ⟨Prod.fst∘c,congrArg Prod.fst z,congrArg Prod.fst o,fun t ht=>(flow t ht).cont.continuousWithinAt,?_⟩
  intro t ht
  have h':=Ioo_subset_Icc_self ht
  obtain ⟨reg,vel⟩:=(flow t h').physical_jet
  refine ⟨reg,?_⟩
  change FutureCausal H.g H.timeDirection (c t).1 (velocity (Prod.fst∘c) t)
  rw [vel]
  exact future t h'

/-- A genuine null flight from a point on BOTH physical boundaries never
ends in the DOC. It need not be known to remain in an individual horizon
chart and its future/past orientation need not be supplied. The return
value at the missing branch of the totalized exponential is also outside,
since it is just the bifurcation point, not another putative geodesic. -/
theorem an_original_exponential_with_null_initial_velocity_at_a_real_bifurcation_event_never_enters_the_physical_exterior
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(null:H.flightEnergy z=0)
    (double:z.1∈H.HplusClosed∩H.HminusClosed):H.actualExpBase z∉H.outside:=by
  classical
  obtain ⟨toPast,toFuture⟩:=H.an_actual_causal_tail_visible_from_the_original_end_cannot_meet_the_opposite_closed_horizon_in_its_respective_direction
  have fail {q:M}(hq:q∈H.outside)(p:CausalReach H.g H.timeDirection z.1 q ∨ CausalReach H.g H.timeDirection q z.1):False:=by
    rcases p with f|b
    · exact (toFuture hq.1 f) double.1
    · exact (toPast hq.2 b) double.2
  by_cases possible:∃v,H.Flight 1 z v
  · obtain ⟨v,fl⟩:=possible
    have endpoint:H.actualExpBase z=v.1:=congrArg Prod.fst (H.actualExpPhase_eq_of_true_flight fl)
    rw [endpoint]
    intro outside
    apply fail outside
    have en:H.flightEnergy v=0:=fl.energy_eq.symm.trans null
    by_cases zero:v.2=0
    · have er:v=(v.1,0):=Prod.ext rfl zero
      have stand:H.Flight 1 (v.1,0) v:=by
        have fr:=Flight.rest (H:=H) v.1 (show (0:ℝ)≤1 by norm_num)
        exact (congrArg (fun q=>H.Flight 1 (v.1,0) q) er).mpr fr
      have state:z=(v.1,0):=fl.left stand
      have p:z.1=v.1:=congrArg Prod.fst (state.trans er.symm)
      rw [p]
      exact Or.inl Relation.ReflTransGen.refl
    · have ng:H.flightDirection v≠0:=by
        intro ortho
        exact (not_lt_of_ge (actualLorentz_nullPerp_nonnegative H.g H.lorentz v.1 v.2 (H.timeDirection v.1) zero en ortho)) (H.timelike_direction v.1)
      rcases lt_or_gt_of_ne ng with future|past
      · exact Or.inl (actual_null_unit_flight_with_true_future_terminal_velocity H fl en future)
      · let B:=H.horizonTimeReverse
        have ff:B.Flight 1 z v:=by
          obtain ⟨hs,c,c0,c1,cf⟩:=fl
          exact ⟨hs,c,c0,c1,fun t ht=>⟨(cf t ht).cont,(cf t ht).read⟩⟩
        have bt:B.flightDirection v<0:=by
          change H.g v.1 v.2 (-H.timeDirection v.1)<0
          rw [map_neg,neg_lt_zero]
          exact past
        have f:=actual_null_unit_flight_with_true_future_terminal_velocity B ff en bt
        have g:=horizon_actual_causalReach_reverse B.g B.timeDirection f
        change CausalReach H.g (fun x=> -(-H.timeDirection x)) v.1 z.1 at g
        exact Or.inr (by simpa only [neg_neg] using g)
  · have fallback:H.actualExpBase z=z.1:=by simp only [ClassificationInput.actualExpBase,ClassificationInput.actualExpPhase,dif_neg possible]
    rw [fallback]
    exact fun h=>fail h (Or.inl Relation.ReflTransGen.refl)

/-- Both entire signed coordinate axes of every genuine mark are excluded.
The lemma is strictly about the physical `g`, `timeDirection` and DOC, not
an inference from the zero set of the surrogate coordinate writing. -/
theorem no_point_of_either_signed_normal_axis_of_a_real_mark_can_be_an_interior_DOC_point
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)}{l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark l)(double:l.point∈H.HplusClosed∩H.HminusClosed)(f u v:ℝ)(uv:u*v=0):
    H.actualExpBase (l.point,u • A.gaugedOutgoing f+v • A.gaugedIncoming f)∉H.outside:=by
  apply an_original_exponential_with_null_initial_velocity_at_a_real_bifurcation_event_never_enters_the_physical_exterior H _ _ double
  let B:ChartBilinear:=H.g l.point
  have times (t:ℝ)(k:SpaceTimeModel)(n:B k k=0):B (t • k) (t • k)=0:=by
    rw [map_smul B,smul_apply,map_smul (B k),smul_eq_mul,smul_eq_mul,n,mul_zero,mul_zero]
  have a0:B (A.phase true).2 (A.phase true).2=0:=(actual_double_axis_true_signed_initial_orientation A true).1
  have b0:B (A.phase false).2 (A.phase false).2=0:=(actual_double_axis_true_signed_initial_orientation A false).1
  change B (u • A.gaugedOutgoing f+v • A.gaugedIncoming f) (u • A.gaugedOutgoing f+v • A.gaugedIncoming f)=0
  rcases mul_eq_zero.mp uv with zl|zr
  · subst u
    rw [zero_smul,zero_add]
    exact times v _ (times _ _ b0)
  · subst v
    rw [zero_smul,add_zero]
    exact times u _ (times f _ a0)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.no_point_of_either_signed_normal_axis_of_a_real_mark_can_be_an_interior_DOC_point
