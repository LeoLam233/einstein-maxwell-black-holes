import TOD6_OTHER_END_ACTUAL_C30R_THE_GENUINE_ORIGINAL_SEPARATED_DOUBLE_LOCUS_HAS_A_PHYSICALLY_MEASURED_POSITIVE_NORMAL_BOOST_COCYCLE_AT_EVERY_REAL_TIME_AND_THE_EXACT_POINTWISE_EXPONENTIAL_CHANGE_UNDER_ANY_ANGULAR_GAUGE_R4
import TOD6_OTHER_END_ACTUAL_C30R_ON_SIGNED_MAXIMAL_PHASES_WITH_A_GENUINE_BIFURCATION_ORIGIN_EQUALITY_OF_THE_SEPARATED_ORIGIN_IS_EQUIVALENT_TO_A_REAL_FINITE_TWO_FACE_WALK_OF_AT_MOST_THREE_ORIGINAL_AXIS_READINGS_R6

import TOD6_OTHER_END_ACTUAL_C30R_ORIGINAL_STATIONARY_TRANSLATION_OF_A_GENUINE_SEPARATED_CORNER_CARRIES_EACH_REGISTERED_OUTGOING_PHASE_TO_THE_SAME_TRUE_AFFINE_GENERATOR_IN_ANY_INDEPENDENTLY_CHOSEN_RECEIVING_FOOT_CHART_R8

import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_KILLING_GROUP_ACTS_JOINTLY_CONTINUOUSLY_FOR_ALL_TIME_ON_THE_WHOLE_TRUE_SEPARATED_BIFURCATION_SURFACE_WITH_ITS_OWN_POINT_PROJECTION_AND_BOTH_CLOSED_HORIZON_LABELS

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
variable [MeasurableSpace M][BorelSpace M]
theorem the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
    (H:ClassificationInput (M:=M) (S:=S)):
    let X:=Bool×(M×SpaceTimeModel)
    let R:=Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
    let T:=fun (s:ℝ)(u:X)=>(u.1,H.stationaryPhase s u.2)
    (∀u v:X,R u v↔(u.1=v.1 ∧ H.originalSameOrientedAffineGenerator u.2 v.2) ∨
       ∃l,H.OriginalSignedCutRayOrigin u.1 u.2 l ∧ H.OriginalSignedCutRayOrigin v.1 v.2 l) ∧
    (∀u v:X,u.1=v.1→(R u v ↔ H.originalSameOrientedAffineGenerator u.2 v.2)) ∧
    Equivalence R ∧ (∀(s:ℝ)(u v:X), R (T s u) (T s v) ↔ R u v):=by
  classical
  intro X R T
  let : T2Space M := H.hausdorff
  have ray:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  have inc:=H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time
  have normal(u v:X):R u v↔(u.1=v.1 ∧ H.originalSameOrientedAffineGenerator u.2 v.2) ∨
       ∃l,H.OriginalSignedCutRayOrigin u.1 u.2 l ∧ H.OriginalSignedCutRayOrigin v.1 v.2 l:=by
    constructor
    · intro path
      induction path with
      | refl => exact Or.inl ⟨rfl,ray.refl _⟩
      | tail path last ih =>
        cases last with
        | ordinary b q w same =>
          rcases ih with ⟨sg,ph⟩ | ⟨l,hu,hq⟩
          · exact Or.inl ⟨sg,ray.trans ph same⟩
          · exact Or.inr ⟨l,hu,inc.2.1 b q w l hq same⟩
        | corner l both A B b c =>
          have atA:H.OriginalSignedCutRayOrigin b (A.phase b) l:=⟨both,A,ray.refl _⟩
          have atB:H.OriginalSignedCutRayOrigin c (B.phase c) l:=⟨both,B,ray.refl _⟩
          exact Or.inr ⟨l,(H.any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction path l).mpr atA,atB⟩
    · rintro (⟨sg,ph⟩ | ⟨l,atU,atV⟩)
      · rcases u with ⟨b,q⟩;rcases v with ⟨c,w⟩
        change b=c at sg
        subst c
        exact Relation.ReflTransGen.single (.ordinary b q w ph)
      · exact (H.two_genuine_signed_phase_labels_with_the_same_physical_bifurcation_origin_join_by_two_ordinary_rereadings_and_one_real_corner_axis_switch_and_this_criterion_is_exact u v l l atU atV).mp rfl
  refine ⟨normal,?_,?_,?_⟩
  · rintro ⟨b,q⟩ ⟨c,w⟩ sg
    change b=c at sg;subst c
    constructor
    · intro walk
      rcases (normal (b,q) (b,w)).mp walk with ⟨_,same⟩ | ⟨l,hq,hw⟩
      · exact same
      obtain ⟨both,A,aq⟩:=hq
      obtain ⟨_,B,bw⟩:=hw
      have g0:H.actualSeparatedStationaryHomeomorph 0 l=l:=
        congrArg Subtype.val (H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow.2.1 (⟨l,both⟩:H.originalPhysicalSeparatedDoubleSurface))
      have sameAt(m)(hm:H.actualSeparatedStationaryHomeomorph 0 l=m)(D:H.ActualDoubleAxisMark m):
          H.originalSameOrientedAffineGenerator (A.phase b) (D.phase b):=by
        subst m
        have s:=ActualDoubleAxisMark.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label l 0 b A D
        have z:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity.2.2 (A.phase b)
        exact (congrArg (fun v:M×SpaceTimeModel=>H.originalSameOrientedAffineGenerator v (D.phase b)) z).mp s.2
      exact ray.trans (ray.symm aq) (ray.trans (sameAt l g0 B) bw)
    · intro h;exact Relation.ReflTransGen.single (.ordinary b q w h)
  · refine ⟨fun _=>.refl,?_,fun a b=>a.trans b⟩
    intro u v path
    rcases (normal u v).mp path with ⟨s,h⟩ | ⟨l,h,k⟩
    · exact (normal v u).mpr (Or.inl ⟨s.symm,ray.symm h⟩)
    · exact (normal v u).mpr (Or.inr ⟨l,k,h⟩)
  · have push(s:ℝ)(u v:X)(path:R u v):R (T s u) (T s v):=by
      apply (normal _ _).mpr
      rcases (normal u v).mp path with ⟨sg,ph⟩ | ⟨l,one,two⟩
      · exact Or.inl ⟨sg,H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.2 _ _ s ph⟩
      · exact Or.inr ⟨H.actualSeparatedStationaryHomeomorph s l,inc.2.2 s _ _ _ one,inc.2.2 s _ _ _ two⟩
    obtain ⟨add,_,zero⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
    have back(s:ℝ)(u:X):T (-s) (T s u)=u:=by
      apply Prod.ext
      · rfl
      change H.stationaryPhase (-s) (H.stationaryPhase s u.2)=u.2
      rw [add,neg_add_cancel,zero]
    intro s u v
    refine ⟨?_,push s u v⟩
    intro h
    have ret:=push (-s) _ _ h
    rw [back,back] at ret
    exact ret
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
