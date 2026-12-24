import C30RSeatEndsEveryMarkNonreturn
open Set Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The physical finite-edge launch is in the original horizon. This does
not identify labels over a double point. -/
theorem original_edge_in_original_horizon {H:ClassificationInput (M:=M) (S:=S)}
    {G:Set H.outside} (l:edgeOf G) : l.val.point∈H.HplusClosed∪H.HminusClosed := by
  let past:=chronoPast H.g H.timeDirection H.saturatedEnd
  let fut:=chronoFuture H.g H.timeDirection H.saturatedEnd
  have cl:=original_actual_side_germ_base_point_in_exterior_closure H.outside l.val
  have cp:=closure_mono (show H.outside⊆past from fun _ h=>h.1) cl
  have cf:=closure_mono (show H.outside⊆fut from fun _ h=>h.2) cl
  by_cases h:l.val.point∈past
  · exact Or.inr ⟨cf,fun i=>l.property.2 ⟨h,interior_subset i⟩⟩
  · exact Or.inl ⟨cp,fun i=>h (interior_subset i)⟩

theorem two_original_edge_labels_over_one_ordinary_event_are_equal
    {H:ClassificationInput (M:=M) (S:=S)} {G:Set H.outside} (x y:edgeOf G)
    (n:x.val.point∉H.HplusClosed∩H.HminusClosed) (eq:x.val.point=y.val.point) : x=y := by
  have shape:(x.val.point∈H.HplusClosed ∧ x.val.point∉H.HminusClosed) ∨
      (x.val.point∈H.HminusClosed ∧ x.val.point∉H.HplusClosed):=by
    rcases original_edge_in_original_horizon x with u|l
    · exact Or.inl ⟨u,fun b=>n ⟨u,b⟩⟩
    · exact Or.inr ⟨l,fun b=>n ⟨b,l⟩⟩
  have a:=H.other_end_actual_ordinary_label_is_single_exterior_germ x.val shape
  have b:=H.other_end_actual_ordinary_label_is_single_exterior_germ y.val (eq ▸ shape)
  rw [eq] at a
  have g:=a.trans b.symm
  apply Subtype.ext
  obtain ⟨⟨p,f,h⟩,hx⟩:=x
  obtain ⟨⟨q,v,l⟩,hy⟩:=y
  change p=q at eq
  change f=v at g
  cases eq
  cases g
  rfl

/-- Any two ordinary cuts on the *whole* physical edge on the same marked
oriented maximal affine geodesic are the same original side label. Positive
flights cannot meet the cut in either direction; at zero both physical
events agree, and an ordinary event has only one exterior side. -/
theorem two_actual_ordinary_edge_labels_on_one_original_maximal_ray_are_the_identical_separated_label
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (x y:edgeOf R.sectionSet) (nx:x.val.point∉H.HplusClosed∩H.HminusClosed) (ny:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (same:H.originalSameOrientedAffineGenerator (k x).2 (v y).2) : x=y := by
  obtain ⟨t,ht,d,dp,hit⟩:=same
  have cx:=H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet x.val x.property.1
  have cy:=H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet y.val y.property.1
  rcases lt_trichotomy t 0 with neg|zero|pos
  · obtain ⟨inI,eq⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time (k x).2 (v y).2 t d dp ht hit
    have no:=(every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mv y ny).2 _ inI (mul_pos (neg_pos.mpr neg) dp)
    apply (no _).elim
    rw [eq];change (k x).2.1∈_;rw [(mk x).1];exact cx
  · subst t
    apply two_original_edge_labels_over_one_ordinary_event_are_equal x y nx
    have start:=(true_zero_read H (k x).2).2
    rw [start] at hit
    have p:(k x).2.1=(v y).2.1:=show (k x).2.1=(phaseScale d (v y).2).1 from congrArg Prod.fst hit
    exact (mk x).1.symm.trans (p.trans (mv y).1)
  · have no:=(every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mk x nx).2 _ ht pos
    apply (no _).elim
    rw [hit];change (v y).2.1∈_;rw [(mv y).1];exact cy

/-- The all-time angular action is intrinsic at ordinary receivers:
its value is independent of the chosen system of axis/travel patches.
This statement works on one fixed physical R20 cut, across all its components. -/
theorem actual_stationary_ray_can_have_at_most_one_ordinary_receiver_of_the_same_physical_sign
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (z:M×SpaceTimeModel)(x y:edgeOf R.sectionSet) (nx:x.val.point∉H.HplusClosed∩H.HminusClosed) (ny:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (xreach:H.originalSameOrientedAffineGenerator z (k x).2) (yreach:H.originalSameOrientedAffineGenerator z (v y).2) : x=y :=
  two_actual_ordinary_edge_labels_on_one_original_maximal_ray_are_the_identical_separated_label R mk mv x y nx ny
    ((H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases).trans
      ((H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases).symm xreach) yreach)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_stationary_ray_can_have_at_most_one_ordinary_receiver_of_the_same_physical_sign
