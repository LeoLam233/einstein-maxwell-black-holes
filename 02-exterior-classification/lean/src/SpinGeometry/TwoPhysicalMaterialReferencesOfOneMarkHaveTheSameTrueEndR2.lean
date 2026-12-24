import C30RSeatEndsEveryActualReferenceFromTheOriginalMixedSectionHasGloballyClosedDeepTailsAndItsOwnCompactPhysicalAnnuliBeforeCountingR2

/-! The same true separated mark fixes a cofinal end, even if the zero-time
reference actually used for the count is different from the smooth material
reference used in the development. No equality of the two affine radii or
injectivity of their pre-counted reference maps is required. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- To meet both arbitrarily short references, choose one interior point of the
same old section in their common marked neighbourhood. Its two height recuts
leave the physical orbit unchanged. -/
theorem two_native_references_of_one_actual_separated_mark_meet_at_arbitrarily_deep_points_of_the_same_original_orbit_space
    {H : ClassificationInput (M:=M) (S:=S)} {R : OriginalC30RSignedDegreeSection H}
    {c : edgeComponents R.sectionSet} (D E : PhysicalReferenceForOneOriginalMark R c)
    (a b : ℝ) (ap : 0<a) (bp : 0<b) :
    (D.b '' {z | z.1.val<a} ∩ E.b '' {z | z.1.val<b}).Nonempty := by
  obtain ⟨l,hl⟩:=c.property
  let y : ↥c.val := ⟨l,hl ▸ mem_connectedComponent⟩
  have cl : y.val.val ∈ closure (actualS1OriginalInteriorLabels H R.sectionSet) :=
    y.val.property.1
  have cover := (D.labelCoverage y a ap).and (E.labelCoverage y b bp)
  obtain ⟨k,atK,kInt⟩ := mem_closure_iff_nhds.mp cl _ cover
  obtain ⟨p,hp,eq⟩ := kInt
  have same : k.point=p.val := by rw [←eq]
  obtain ⟨z,za,zu,zp⟩ := atK.1 p same hp
  obtain ⟨w,wb,wu,wp⟩ := atK.2 p same hp
  have zd := (D.present z zu).2
  have we := (E.present w wu).2
  rw [zp] at zd
  rw [wp] at we
  refine ⟨H.actualOrbitProjection p,?_,?_⟩
  · exact ⟨(z.1,D.P.eval (-(D.h (z.1.val,z.2))) z.2),za,zd.symm⟩
  · exact ⟨(w.1,E.P.eval (-(E.h (w.1.val,w.2))) w.2),wb,we.symm⟩

/-- Crossing the boundary of the other short reference would meet its compact
radius slice. The whole sufficiently deep connected first arm misses that
slice and meets the second, so it must stay entirely in the second open arm. -/
theorem two_actual_zero_time_references_with_the_same_separated_original_mark_have_identical_deep_end_filters_before_any_global_count
    {H : ClassificationInput (M:=M) (S:=S)} {R : OriginalC30RSignedDegreeSection H}
    {c : edgeComponents R.sectionSet} (D E : PhysicalReferenceForOneOriginalMark R c) :
    (∀ b>0, ∃ a>0, D.b '' {z | z.1.val<a} ⊆ E.b '' {z | z.1.val<b}) ∧
    (∀ a>0, ∃ b>0, E.b '' {z | z.1.val<b} ⊆ D.b '' {z | z.1.val<a}) := by
  have inclusion (A B : PhysicalReferenceForOneOriginalMark R c)
      (b : ℝ) (bp : 0<b) : ∃ a>0, A.b '' {z | z.1.val<a} ⊆ B.b '' {z | z.1.val<b} := by
    let v := min b (B.use/2)
    have vp : 0<v := lt_min bp (half_pos B.positive)
    have va : v<B.a :=
      ((min_le_right _ _).trans_lt (half_lt_self B.positive)).trans_le B.bound
    let rim := B.b '' {z | v≤z.1.val ∧ z.1.val≤v}
    let U := B.b '' {z | z.1.val<v}
    let C := B.b '' {z | z.1.val≤v}
    have physical := each_actual_compact_labelled_reference_in_the_original_orbit_space_has_closed_inner_tails_compact_physical_annuli_and_connected_open_deeper_sides_before_any_count B
    have cr : IsCompact rim := physical.1 v v vp le_rfl va
    have co : IsOpen Cᶜ := (physical.2.1 v vp va).isOpen_compl
    have uo : IsOpen U := (physical.2.2 v vp va).2
    obtain ⟨a,ap,avoid⟩ := A.escape rim cr
    have fit : a<A.a := ap.2.trans_le A.bound
    let G := A.b '' {z | z.1.val<a}
    have gc : IsPreconnected G :=
      ((each_actual_compact_labelled_reference_in_the_original_orbit_space_has_closed_inner_tails_compact_physical_annuli_and_connected_open_deeper_sides_before_any_count A).2.2 a ap.1 fit).1.isPreconnected
    have dis : Disjoint U Cᶜ := by
      rw [Set.disjoint_left]
      rintro q ⟨z,zv,rfl⟩ qc
      have hz : z.1.val<v := zv
      exact qc ⟨z,(show z.1.val≤v from hz.le),rfl⟩
    have covers : G ⊆ U ∪ Cᶜ := by
      intro q h
      by_cases hc : q∈C
      · obtain ⟨z,zv,ze⟩ := hc
        have strict : z.1.val<v := by
          by_contra hv
          obtain ⟨w,wa,we⟩ := h
          apply avoid w.1 wa w.2
          change A.b w ∈ rim
          exact ⟨z,⟨le_of_not_gt hv,zv⟩,ze.trans we.symm⟩
        exact Or.inl ⟨z,strict,ze⟩
      · exact Or.inr hc
    have meet : (G∩U).Nonempty :=
      two_native_references_of_one_actual_separated_mark_meet_at_arbitrarily_deep_points_of_the_same_original_orbit_space A B a v ap.1 vp
    have all := gc.subset_left_of_subset_union uo co dis covers meet
    refine ⟨a,ap.1,?_⟩
    rintro q h
    obtain ⟨z,zv,ze⟩ := all h
    have hz : z.1.val<v := zv
    exact ⟨z,(show z.1.val<b from hz.trans_le (min_le_left _ _)),ze⟩
  exact ⟨inclusion D E,inclusion E D⟩
end
end EMClassification.C30RSeatEnds

#print axioms EMClassification.C30RSeatEnds.two_native_references_of_one_actual_separated_mark_meet_at_arbitrarily_deep_points_of_the_same_original_orbit_space
#print axioms EMClassification.C30RSeatEnds.two_actual_zero_time_references_with_the_same_separated_original_mark_have_identical_deep_end_filters_before_any_global_count
