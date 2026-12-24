import C30RSeatEndsAllRayLabels
import C30RSeatEndsCrossedAxes
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem every_registration_reads_the_same_original_origin
    {H:ClassificationInput (M:=M) (S:=S)} {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark o)(b:Bool)(z:M×SpaceTimeModel)(origin:H.OriginalSignedCutRayOrigin b z o) :
    H.originalSameOrientedAffineGenerator (A.phase b) z := by
  have self:H.OriginalSignedCutRayOrigin b (A.phase b) o:=⟨origin.1,A,H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _⟩
  obtain ⟨walk,single,_,_⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  exact (single (b,A.phase b) (b,z) rfl).mp ((walk (b,A.phase b) (b,z)).mpr (Or.inr ⟨o,self,origin⟩))

theorem an_ordinary_R20_label_has_an_attained_positive_angular_read_in_every_physical_registration_of_its_bifurcation_origin
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (x:edgeOf R.sectionSet)(ord:x.val.point∉H.HplusClosed∩H.HminusClosed)
    {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark o)(origin:H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o) :
    let b:=(k x).1
    ∃ t,0<t ∧ t∈H.originalCenteredAffineDomain (A.phase b) ∧ (H.originalCenteredAffinePhase (A.phase b) t).1=x.val.point := by
  intro b
  obtain ⟨r,hr,scale,dp,hit⟩:=every_registration_reads_the_same_original_origin A b (k x).2 origin
  have point:(H.originalCenteredAffinePhase (A.phase b) r).1=x.val.point:=(show (H.originalCenteredAffinePhase (A.phase b) r).1=(phaseScale scale (k x).2).1 from congrArg Prod.fst hit).trans (mk x).1
  have ordinary:x.val.point∈(if b then H.Hplus else H.Hminus):=by
    have h:=(mk x).2.2.2 ord
    cases d:b
    · have s:(k x).1=false:=d
      rw [s] at h
      exact ⟨H.horizonTimeReverse_future_horizon ▸ h.1.1,H.horizonTimeReverse_chronoFuture ▸ h.1.2⟩
    · have s:(k x).1=true:=d
      rw [s] at h;exact h.1
  exact ⟨r,the_physical_signed_affine_read_from_a_genuine_bifurcation_origin_to_its_ordinary_sheet_is_strictly_positive origin.1 A b r hr (point.symm ▸ ordinary),hr,point⟩

private theorem real_double_is_its_marked_origin
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (x:edgeOf R.sectionSet)(db:x.val.point∈H.HplusClosed∩H.HminusClosed)
    {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(origin:H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o) : x.val=o := by
  have up:(k x).1=true:=(mk x).2.1.mpr db.1
  obtain ⟨A,matchA⟩:=(mk x).2.2.1 db
  have self:H.OriginalSignedCutRayOrigin (k x).1 (k x).2 x.val:=by
    rw [up,matchA]
    exact ⟨db,A,H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _⟩
  exact (H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time).1 _ _ _ _ self origin

private theorem ordinary_cannot_read_another_actual_cut_corner_as_its_own_origin
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (x y:edgeOf R.sectionSet)(ord:x.val.point∉H.HplusClosed∩H.HminusClosed)
    (org:H.OriginalSignedCutRayOrigin (k x).1 (k x).2 y.val) : False := by
  have origin_copy:=org
  obtain ⟨_,A,_⟩:=origin_copy
  obtain ⟨r,rp,ri,pt⟩:=an_ordinary_R20_label_has_an_attained_positive_angular_read_in_every_physical_registration_of_its_bifurcation_origin R mk x ord A org
  have bad:=on_both_actual_axes_of_every_registered_original_double_label_no_positive_flight_can_return_to_the_cut_closure R y A _ r ri rp
  rw [pt] at bad
  exact bad (H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet x.val x.property.1)

private theorem unequal_ordinary_signs_cannot_occupy_one_origin
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)(mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (x y:edgeOf R.sectionSet)(nx:x.val.point∉H.HplusClosed∩H.HminusClosed)(ny:y.val.point∉H.HplusClosed∩H.HminusClosed)
    {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}(ox:H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o)(oy:H.OriginalSignedCutRayOrigin (v y).1 (v y).2 o)
    (xs:(k x).1=true)(ys:(v y).1=false) : False := by
  have origin_copy:=ox
  obtain ⟨_,A,_⟩:=origin_copy
  obtain ⟨r,rp,ri,xp⟩:=an_ordinary_R20_label_has_an_attained_positive_angular_read_in_every_physical_registration_of_its_bifurcation_origin R mk x nx A ox
  obtain ⟨s,sp,si,yp⟩:=an_ordinary_R20_label_has_an_attained_positive_angular_read_in_every_physical_registration_of_its_bifurcation_origin R mv y ny A oy
  rw [xs] at ri xp
  rw [ys] at si yp
  apply opposite_positive_axes_of_a_true_bifurcate_origin_cannot_both_meet_the_same_R20_cut R A r s rp sp ri si
  rw [xp,yp]
  exact ⟨H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet x.val x.property.1,H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet y.val y.property.1⟩

/-- Any finite itinerary, allowing unrestricted genuine sign changes at
actual bifurcations, has at most one original separated cut label. This
eliminates angular multiplicity even between distinct components; it is
not a claim of local invertibility of the quotient reference collar. -/
theorem every_signed_maximal_generator_class_hits_the_full_R20_finite_edge_in_at_most_one_genuine_separated_label
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)(mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (x y:edgeOf R.sectionSet)(reach:Relation.ReflTransGen H.OriginalSignedGeneratorReadStep (k x) (v y)) : x=y := by
  have forms:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  by_cases eq:(k x).1=(v y).1
  · exact one_true_oriented_maximal_affine_ray_has_at_most_one_original_R20_edge_label R mk mv x y ((forms.2.1 _ _ eq).mp reach)
  rcases (forms.1 _ _).mp reach with ⟨same,_⟩|⟨o,ox,oy⟩
  · exact (eq same).elim
  by_cases dx:x.val.point∈H.HplusClosed∩H.HminusClosed
  · have x0:=real_double_is_its_marked_origin R mk x dx ox
    by_cases dy:y.val.point∈H.HplusClosed∩H.HminusClosed
    · exact Subtype.ext (x0.trans (real_double_is_its_marked_origin R mv y dy oy).symm)
    · exact (ordinary_cannot_read_another_actual_cut_corner_as_its_own_origin R mv y x dy (x0.symm ▸ oy)).elim
  by_cases dy:y.val.point∈H.HplusClosed∩H.HminusClosed
  · have y0:=real_double_is_its_marked_origin R mv y dy oy
    exact (ordinary_cannot_read_another_actual_cut_corner_as_its_own_origin R mk x y dx (y0.symm ▸ ox)).elim
  cases a:(k x).1 <;> cases b:(v y).1
  · exact (eq (a.trans b.symm)).elim
  · exact (unequal_ordinary_signs_cannot_occupy_one_origin R mv mk y x dy dx oy ox b a).elim
  · exact (unequal_ordinary_signs_cannot_occupy_one_origin R mk mv x y dx dy ox oy a b).elim
  · exact (eq (a.trans b.symm)).elim
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_signed_maximal_generator_class_hits_the_full_R20_finite_edge_in_at_most_one_genuine_separated_label
