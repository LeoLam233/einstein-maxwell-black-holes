import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_DOUBLE_LABELS_ON_THE_SAME_REAL_ORIENTED_AFFINE_GENERATOR_OF_THE_SAME_SIGN_MUST_COINCIDE_IN_THE_SEPARATED_COMPLETION_R8
import TOD6_OTHER_END_ACTUAL_C30R_THE_BARE_ORIGINAL_ORDINARY_HORIZON_PHASE_CLASS_IS_INHABITED_BY_A_REAL_HORIZON_ARC_AND_OWNS_A_UNIQUE_OBSERVER_NORMALIZED_PHYSICAL_GENERATOR_INDEPENDENT_OF_ANY_SMOOTH_TIME_DIRECTION_R5
import TOD6_OTHER_END_ACTUAL_C30R_REVERSING_THE_TIME_ORIENTATION_AND_THE_KILLING_FIELD_OF_THE_ORIGINAL_SPACETIME_PRESERVES_THE_EXACT_MAXIMAL_AFFINE_PARAMETER_DOMAIN_AND_EVERY_PHYSICAL_EVENT_AND_VELOCITY_R2
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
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

namespace ClassificationInput

theorem every_same_ray_read_for_the_physically_time_reversed_spacetime_is_exactly_the_unreversed_oriented_maximal_affine_relation
    (H:ClassificationInput (M:=M) (S:=S))(z w:M×SpaceTimeModel):
    H.horizonTimeReverse.originalSameOrientedAffineGenerator z w↔H.originalSameOrientedAffineGenerator z w:=by
  obtain ⟨dom,path⟩:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch z
  constructor
  · rintro ⟨t,ht,a,hp,r⟩
    have ht':t∈H.originalCenteredAffineDomain z:=dom ▸ ht
    exact ⟨t,ht',a,hp,(path ht').symm.trans r⟩
  · rintro ⟨t,ht,a,hp,r⟩
    exact ⟨t,dom.symm ▸ ht,a,hp,(path ht).trans r⟩

theorem the_actual_separated_finite_edge_has_a_single_choice_of_true_signed_generator_marks_the_double_branch_is_its_own_label_and_the_ordinary_branch_agrees_with_every_actual_future_or_past_sheet_arc
    [MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))
    (edge:∀l∈C,l.point∈H.HplusClosed∪H.HminusClosed):
    ∃k:C→Bool×(M×SpaceTimeModel),∀x:C,let l:=x.val;let p:=l.point;let b:Bool:=(k x).1;let z:=(k x).2
      z.1=p ∧ (b=true↔p∈H.HplusClosed) ∧
      (p∈H.HplusClosed∩H.HminusClosed→∃A:H.ActualDoubleAxisMark l,z=A.phase true) ∧
      (p∉H.HplusClosed∩H.HminusClosed→let Q:=if b then H else H.horizonTimeReverse
        p∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity p z.2 ∧
        ∀v:TVec p,Q.trueOrientedOrdinaryHorizonVelocity p v→
        (∃a:ℝ,0<a ∧ v=a • z.2) ∧ H.originalSameOrientedAffineGenerator (p,v) z):=by
  classical
  let Mks:=Bool×(M×SpaceTimeModel)
  let P:=(chronoPast H.g H.timeDirection H.saturatedEnd);let F:=(chronoFuture H.g H.timeDirection H.saturatedEnd)
  have physical(p:M)(hp:p∈closure H.outside):p∈closure P ∧ p∈closure F:=
    ⟨closure_mono (show H.outside⊆P from fun _ h=>h.1) hp,closure_mono (show H.outside⊆F from fun _ h=>h.2) hp⟩
  have real(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):l.point∈closure H.outside:=by
    obtain ⟨V,⟨D,which⟩,hV,_⟩:=l.actual
    rcases which with rfl|rfl
    · exact closure_mono D.pos_in hV
    · exact closure_mono D.neg_in hV
  have input(x:C):∃j:Mks,let l:=x.val;let p:=l.point;let b:=j.1;let z:=j.2
      z.1=p ∧ (b=true↔p∈H.HplusClosed) ∧
      (p∈H.HplusClosed∩H.HminusClosed→∃A:H.ActualDoubleAxisMark l,z=A.phase true) ∧
      (p∉H.HplusClosed∩H.HminusClosed→let Q:=if b then H else H.horizonTimeReverse
        p∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity p z.2 ∧
        ∀v:TVec p,Q.trueOrientedOrdinaryHorizonVelocity p v→
        (∃a:ℝ,0<a ∧ v=a • z.2) ∧ H.originalSameOrientedAffineGenerator (p,v) z):=by
    let l:=x.val;let p:=l.point
    have cl:=physical p (real l)
    by_cases dbl:p∈H.HplusClosed∩H.HminusClosed
    · obtain ⟨A⟩:=H.both_genuine_normalized_axes_at_each_actual_separated_double_corner_own_their_original_positive_interior_side_and_canonical_physical_columns l dbl.1 dbl.2
      exact ⟨(true,A.phase true),rfl,⟨fun _=>dbl.1,fun _=>rfl⟩,fun _=>⟨A,rfl⟩,fun no=>(no dbl).elim⟩
    · by_cases upper:p∈H.HplusClosed
      · have notLower:p∉H.HminusClosed:=fun low=>dbl ⟨upper,low⟩
        have inside:p∈interior F:=by by_contra no;exact notLower ⟨cl.2,no⟩
        have ord:p∈H.Hplus:=⟨upper,interior_subset inside⟩
        obtain ⟨v,hv,all⟩:=H.the_original_true_generator_at_every_ordinary_future_horizon_event_is_realized_by_a_native_horizon_arc_and_is_independent_of_the_chosen_local_room p ord
        refine ⟨(true,p,v),rfl,⟨fun _=>upper,fun _=>rfl⟩,fun h=>(dbl h).elim,fun _=>⟨ord,hv,?_⟩⟩
        intro w hw
        exact ⟨(all w hw).1,(all w hw).2.2⟩
      · let B:=H.horizonTimeReverse
        have lower:p∈H.HminusClosed:=(edge l x.property).resolve_left upper
        have inside:p∈interior P:=by by_contra no;exact upper ⟨cl.1,no⟩
        have face:B.HplusClosed=H.HminusClosed:=H.horizonTimeReverse_future_horizon
        have past:chronoFuture B.g B.timeDirection B.saturatedEnd=P:=H.horizonTimeReverse_chronoFuture
        have ord:p∈B.Hplus:=⟨face.symm ▸ lower,past.symm ▸ (show p∈P from interior_subset inside)⟩
        obtain ⟨v,hv,all⟩:=B.the_original_true_generator_at_every_ordinary_future_horizon_event_is_realized_by_a_native_horizon_arc_and_is_independent_of_the_chosen_local_room p ord
        refine ⟨(false,p,v),rfl,⟨fun h=>Bool.noConfusion h,fun h=>(upper h).elim⟩,fun h=>(dbl h).elim,fun _=>⟨ord,hv,?_⟩⟩
        intro w hw
        exact ⟨(all w hw).1,(H.every_same_ray_read_for_the_physically_time_reversed_spacetime_is_exactly_the_unreversed_oriented_maximal_affine_relation _ _).mp (all w hw).2.2⟩
  exact ⟨fun x=>Classical.choose (input x),fun x=>Classical.choose_spec (input x)⟩
variable [MeasurableSpace M][BorelSpace M]

def IntrinsicMixedFiniteSectionMark (H:ClassificationInput (M:=M) (S:=S))
    (C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))(k:C→Bool×(M×SpaceTimeModel)):Prop:=
    ∀x:C,let l:=x.val;let p:=l.point;let b:Bool:=(k x).1;let z:=(k x).2
      z.1=p ∧ (b=true↔p∈H.HplusClosed) ∧
      (p∈H.HplusClosed∩H.HminusClosed→∃A:H.ActualDoubleAxisMark l,z=A.phase true) ∧
      (p∉H.HplusClosed∩H.HminusClosed→let Q:=if b then H else H.horizonTimeReverse
        p∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity p z.2 ∧
        ∀v:TVec p,Q.trueOrientedOrdinaryHorizonVelocity p v→
        (∃a:ℝ,0<a ∧ v=a • z.2) ∧ H.originalSameOrientedAffineGenerator (p,v) z)

theorem every_complete_genuine_separated_finite_section_has_intrinsic_mixed_marks
    (H:ClassificationInput (M:=M) (S:=S))(C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))
    (edge:∀x∈C,x.point∈H.HplusClosed∪H.HminusClosed):
    ∃k,H.IntrinsicMixedFiniteSectionMark C k:=
  H.the_actual_separated_finite_edge_has_a_single_choice_of_true_signed_generator_marks_the_double_branch_is_its_own_label_and_the_ordinary_branch_agrees_with_every_actual_future_or_past_sheet_arc C edge

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_separated_finite_edge_has_a_single_choice_of_true_signed_generator_marks_the_double_branch_is_its_own_label_and_the_ordinary_branch_agrees_with_every_actual_future_or_past_sheet_arc
