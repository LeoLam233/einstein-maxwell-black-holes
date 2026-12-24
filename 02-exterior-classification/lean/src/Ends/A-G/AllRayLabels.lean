import C30RSeatEndsDoubleNonreturn
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem no_positive_flight_of_any_intrinsic_mark_of_the_actual_finite_edge_meets_its_section
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (x:edgeOf R.sectionSet)(t:ℝ)(ht:t∈H.originalCenteredAffineDomain (k x).2)(pos:0<t) :
    (H.originalCenteredAffinePhase (k x).2 t).1∉closure ((Subtype.val:H.outside→M) '' R.sectionSet) := by
  by_cases db:x.val.point∈H.HplusClosed∩H.HminusClosed
  · obtain ⟨A,eq⟩:=(mk x).2.2.1 db
    rw [eq] at ht ⊢
    exact on_both_actual_axes_of_every_registered_original_double_label_no_positive_flight_can_return_to_the_cut_closure R x A true t ht pos
  · exact (every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mk x db).2 t ht pos

/-- All original finite edge labels, regardless of type or component.
If their positively oriented intrinsic affine rays agree, the original
separated labels agree. At a double event equality of the ambient event
alone would not suffice: the original physical same-axis theorem is used. -/
theorem one_true_oriented_maximal_affine_ray_has_at_most_one_original_R20_edge_label
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (x y:edgeOf R.sectionSet) (same:H.originalSameOrientedAffineGenerator (k x).2 (v y).2) : x=y := by
  obtain ⟨t,ht,d,dp,hit⟩:=same
  have cx:=H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet x.val x.property.1
  have cy:=H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet y.val y.property.1
  rcases lt_trichotomy t 0 with neg|zero|pos
  · obtain ⟨hi,eq⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time (k x).2 (v y).2 t d dp ht hit
    apply (no_positive_flight_of_any_intrinsic_mark_of_the_actual_finite_edge_meets_its_section R mv y _ hi (mul_pos (neg_pos.mpr neg) dp) _).elim
    rw [eq];change (k x).2.1∈_; rw [(mk x).1];exact cx
  · subst t
    have start:=(true_zero_read H (k x).2).2
    have v0:=(start.symm.trans hit)
    have e0:(k x).2.1=(v y).2.1:=show (k x).2.1=(phaseScale d (v y).2).1 from congrArg Prod.fst v0
    have eq:x.val.point=y.val.point:=(mk x).1.symm.trans (e0.trans (mv y).1)
    by_cases db:x.val.point∈H.HplusClosed∩H.HminusClosed
    · have db':y.val.point∈H.HplusClosed∩H.HminusClosed:=eq ▸ db
      obtain ⟨A,ka⟩:=(mk x).2.2.1 db
      obtain ⟨B,vb⟩:=(mv y).2.2.1 db'
      have same:H.originalSameOrientedAffineGenerator (A.phase true) (B.phase true):=by rw [←ka,←vb];exact ⟨0,ht,d,dp,hit⟩
      exact Subtype.ext (A.equality_of_the_true_oriented_maximal_affine_generators_for_two_actual_same_sign_double_labels_forces_equality_of_the_separated_labels_not_merely_the_physical_origins B true db db' same)
    · exact two_original_edge_labels_over_one_ordinary_event_are_equal x y db eq
  · apply (no_positive_flight_of_any_intrinsic_mark_of_the_actual_finite_edge_meets_its_section R mk x t ht pos _).elim
    rw [hit];change (v y).2.1∈_;rw [(mv y).1];exact cy

theorem actual_all_time_stationary_transport_has_only_one_receiving_separated_edge_label_in_its_final_sign
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (z:Bool×(M×SpaceTimeModel))(x y:edgeOf R.sectionSet)(sign:(k x).1=(v y).1)
    (step₁:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep z (k x))
    (step₂:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep z (v y)) : x=y := by
  obtain ⟨_,normal,eq,_⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  apply one_true_oriented_maximal_affine_ray_has_at_most_one_original_R20_edge_label R mk mv x y
  apply (normal (k x) (v y) sign).mp
  exact (eq.symm step₁).trans step₂
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_true_oriented_maximal_affine_ray_has_at_most_one_original_R20_edge_label
#print axioms EMClassification.C30RSeatEnds.actual_all_time_stationary_transport_has_only_one_receiving_separated_edge_label_in_its_final_sign
