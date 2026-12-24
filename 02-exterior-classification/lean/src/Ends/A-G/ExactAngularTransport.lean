import C30RSeatEndsAllSignedFibers
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem all_intrinsic_normalizations_of_one_edge_label_read_the_same_signed_class
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)(mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (x:edgeOf R.sectionSet) : Relation.ReflTransGen H.OriginalSignedGeneratorReadStep (k x) (v x) := by
  obtain ⟨normal,signed,_,_⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  by_cases db:x.val.point∈H.HplusClosed∩H.HminusClosed
  · have atX(α:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(m:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) α):H.OriginalSignedCutRayOrigin (α x).1 (α x).2 x.val:=by
      obtain ⟨A,hit⟩:=(m x).2.2.1 db
      rw [(m x).2.1.mpr db.1,hit]
      exact ⟨db,A,H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _⟩
    exact (normal _ _).mpr (Or.inr ⟨x.val,atX k mk,atX v mv⟩)
  · have same:(k x).1=(v x).1:=by
      have iff:((k x).1=true)↔(v x).1=true:=((mk x).2.1).trans ((mv x).2.1).symm
      cases h:(k x).1 <;> cases g:(v x).1 <;> simp [h,g] at iff ⊢
    obtain ⟨_,a,ap,scale⟩:=all_intrinsic_ordinary_marks_at_the_same_real_edge_point_are_positive_rescalings R mk mv x db
    exact (signed _ _ same).mpr (H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.symm
      (H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.1 _ _ a ap scale))

/-- On the entire finite edge there is EXACTLY one intrinsic physical angular
recipient at every stationary time, for independent input and output ray
normalizations, even after any number of changes of null face. The action is
jointly continuous, invertible and preserves actual separated bifurcate origins.
No recipient chart, branch count or clock is passed in. -/
theorem the_full_R20_edge_has_an_intrinsic_all_time_action_and_exactly_one_physical_angular_recipient_across_any_number_of_axis_changes
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    let E:=edgeOf R.sectionSet
    ∃P:ℝ→E→E,Continuous (fun a:ℝ×E=>P a.1 a.2) ∧ (∀x,P 0 x=x) ∧
      (∀s t x,P (s+t) x=P s (P t x)) ∧ (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
      ∀(k v:E→Bool×(M×SpaceTimeModel)), H.IntrinsicMixedFiniteSectionMark E k → H.IntrinsicMixedFiniteSectionMark E v →
        ∀s x,(∀y:E, Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (v y) ↔ y=P s x) ∧
        ∀o,H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o →
            H.OriginalSignedCutRayOrigin (v (P s x)).1 (v (P s x)).2 (H.actualSeparatedStationaryHomeomorph s o) := by
  intro E
  obtain ⟨j,P,mj,cont,idP,law,inv,route,_,_⟩:=H.the_whole_actual_R20_mixed_edge_has_one_jointly_continuous_all_time_stationary_action_and_exact_original_ray_origins R
  obtain ⟨_,_,eq,translate⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  refine ⟨P,cont,idP,law,inv,?_⟩
  intro k v mk mv s x
  have launched:=all_intrinsic_normalizations_of_one_edge_label_read_the_same_signed_class R mk mj x
  have got:=all_intrinsic_normalizations_of_one_edge_label_read_the_same_signed_class R mj mv (P s x)
  have real:=((translate s (k x) (j x)).mpr launched).trans ((route s x).trans got)
  constructor
  · intro y
    constructor
    · intro other
      exact every_signed_maximal_generator_class_hits_the_full_R20_finite_edge_in_at_most_one_genuine_separated_label R mv mv y (P s x) ((eq.symm other).trans real)
    · rintro rfl;exact real
  · intro o orig
    have move:=(H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time).2.2 s (k x).1 (k x).2 o orig
    exact (H.any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction real _).mp move
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_R20_edge_has_an_intrinsic_all_time_action_and_exactly_one_physical_angular_recipient_across_any_number_of_axis_changes
