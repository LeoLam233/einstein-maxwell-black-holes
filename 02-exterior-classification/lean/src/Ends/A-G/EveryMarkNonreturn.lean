import C30RSeatEndsMixedGlobal
import C30RSeatEndsAffineUniqueness
open Set Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- At each ordinary label the signed physical launch is unique up to a
positive affine rescaling, not merely equivalent as a class of formal labels. -/
theorem all_intrinsic_ordinary_marks_at_the_same_real_edge_point_are_positive_rescalings
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (l:edgeOf R.sectionSet) (ord:l.val.point∉H.HplusClosed∩H.HminusClosed) :
    (k l).2.2≠0 ∧ ∃a:ℝ,0<a ∧ (v l).2=phaseScale a (k l).2 := by
  let p:=l.val.point
  have signs:(k l).1=(v l).1:=by
    have iff:((k l).1=true) ↔ (v l).1=true:=((mk l).2.1).trans ((mv l).2.1).symm
    cases h:(k l).1 <;> cases g:(v l).1 <;> simp [h,g] at iff ⊢
  let J:=if (k l).1 then H else H.horizonTimeReverse
  have ko:=(mk l).2.2.2 ord
  have vo:=(mv l).2.2.2 ord
  rw [←signs] at vo
  have kg:J.trueOrientedOrdinaryHorizonVelocity p (k l).2.2:=ko.2.1
  have vg:J.trueOrientedOrdinaryHorizonVelocity p (v l).2.2:=vo.2.1
  have k0:(k l).2.2≠0:=by
    intro eq
    have h0:((k l).2.2:TVec p)=(0:TVec p):=eq
    have neg:J.g p ((k l).2.2:TVec p) (J.timeDirection p)<0:=kg.2.1
    rw [h0,map_zero,zero_apply] at neg
    exact (lt_irrefl 0) neg
  obtain ⟨⟨a,ap,same⟩,_,_⟩:=J.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class p ko.1 _ _ vg kg
  exact ⟨k0,a,ap,Prod.ext ((mv l).1.trans (mk l).1.symm) same⟩

/-- Nonreturn holds in the original metric for *every* intrinsic family,
in particular the very one used by the all-time mixed edge action. -/
theorem every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet) (ord:l.val.point∉H.HplusClosed∩H.HminusClosed) :
    (k l).2.2≠0 ∧ ∀t∈H.originalCenteredAffineDomain (k l).2,0<t →
      (H.originalCenteredAffinePhase (k l).2 t).1∉closure ((Subtype.val:H.outside→M) '' R.sectionSet) := by
  obtain ⟨v,mv,paid⟩:=the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet R
  obtain ⟨nz,a,ap,base⟩:=all_intrinsic_ordinary_marks_at_the_same_real_edge_point_are_positive_rescalings R mk mv l ord
  obtain ⟨at0,beg⟩:=true_zero_read H (v l).2
  refine ⟨nz,?_⟩
  intro t ht tp inside
  obtain ⟨inI,eq⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic (v l).2 (k l).2 0 a ap at0 (beg.trans base) t ht
  simp only [add_zero] at inI eq
  exact (paid l).1 ord _ inI (div_pos tp ap) (by rw [eq];exact inside)

/-- The same physical section, the same global label action and the same
phases at all times. A receiver on either ordinary sheet has a unique
actual affine reading and a unique reciprocal reading to the launch. -/
theorem the_whole_mixed_edge_transports_ordinary_labels_with_unique_two_way_physical_affine_position_and_speed
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    let E:=edgeOf R.sectionSet
    ∃(k:E→Bool×(M×SpaceTimeModel))(P:ℝ→E→E),H.IntrinsicMixedFiniteSectionMark E k ∧
      Continuous (fun a:ℝ×E=>P a.1 a.2) ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k (P s x))) ∧
      (∀s x o,H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o →
        H.OriginalSignedCutRayOrigin (k (P s x)).1 (k (P s x)).2 (H.actualSeparatedStationaryHomeomorph s o)) ∧
      ∀s x,(k x).1=(k (P s x)).1 → (P s x).val.point∉H.HplusClosed∩H.HminusClosed →
        let z:=H.stationaryPhase s (k x).2;let w:=(k (P s x)).2
        ∃b:ℝ×ℝ,ActualAffineRead H z w b ∧ ActualAffineRead H w z (reverseRead b) ∧
          (∀e,ActualAffineRead H z w e→e=b) ∧ (∀e,ActualAffineRead H w z e→e=reverseRead b) := by
  intro E
  obtain ⟨k,P,mk,jc,z,g,_,steps,alltime,orig⟩:=H.the_whole_actual_R20_mixed_edge_has_one_jointly_continuous_all_time_stationary_action_and_exact_original_ray_origins R
  refine ⟨k,P,mk,jc,z,g,steps,orig,?_⟩
  intro s x sign ord a w
  obtain ⟨nz,no⟩:=every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mk (P s x) ord
  apply true_unique_read_in_both_directions H a w nz _ (alltime s x sign)
  intro t ti tp eq
  apply no t ti tp
  rw [eq,(mk (P s x)).1]
  exact H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet _ (P s x).property.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_mixed_edge_transports_ordinary_labels_with_unique_two_way_physical_affine_position_and_speed
