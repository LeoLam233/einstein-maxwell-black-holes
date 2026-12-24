import TOD4_TOD5_GRAPH_ACTUAL_THE_NATIVE_MARKED_LOG_RADIUS_COLLARS_LEAVE_ONE_COMPACT_CORE_AND_EXACT_OPEN_INITIAL_AND_FINAL_SWITCHING_WINDOWS_R4

namespace EMClassification.Tod4
open Set Function TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Pushing an original marked cut farther into each of its own
physical products cannot uncover a new noncompact core. -/
theorem c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth
    {Q I:Type*}[TopologicalSpace Q][Finite I]
    (C:ActualGraphNativeLogClockCollars Q I)(d:I→ℝ)
    (late:∀i,C.start i≤d i) :
    IsCompact (⋃ i,(C.above i (d i) : Set Q))ᶜ := by
  let A (i:I):Set Q:=(C.room i : Set Q)∩(C.depth i) ⁻¹' Icc (C.start i) (d i)
  have cp:IsCompact (⋃i,A i):=isCompact_iUnion (fun i=>C.compactSlab i (d i) (late i))
  have cl:IsClosed (⋃i,(C.above i (d i):Set Q))ᶜ:=
    (isOpen_iUnion (fun i=>(C.above i (d i)).isOpen)).isClosed_compl
  refine (C.initialComplement.union cp).of_isClosed_subset cl ?_
  intro x hx
  by_cases h:x∈⋃ i,(C.above i (C.start i):Set Q)
  · obtain ⟨i,hi⟩:=mem_iUnion.mp h
    have bd:¬ d i<C.depth i x:=fun hn=>hx (mem_iUnion.mpr ⟨i,hi.1,hn⟩)
    exact Or.inr (mem_iUnion.mpr ⟨i,hi.1,hi.2.le,le_of_not_gt bd⟩)
  · exact Or.inl h

theorem c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(A:Set ℝ)
    (fit:A×ˢ(univ:Set Y)⊆e.target) :
    e.source∩(fun q=>(e q).1) ⁻¹' A=e.symm '' (A×ˢ(univ:Set Y)) := by
  ext q
  constructor
  · intro qh
    exact ⟨e q,⟨qh.2,mem_univ _⟩,e.left_inv qh.1⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨e.map_target (fit hz),?_⟩
    change (e (e.symm z)).1∈A
    rw [e.right_inv (fit hz)]
    exact hz.1

/-- Keep the original Q and all its marked ends. Trim or retime
each end inside its actual old room; only cofinal inclusion at
one true starting depth is needed to pay the new compact core.
No uniform comparison between different ends is used. -/
theorem c30rTod5_cofinal_replacements_in_the_same_disjoint_original_rooms_pay_their_own_whole_native_log_clock_book
    {Q I:Type*}[TopologicalSpace Q][Finite I]
    {Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    (C:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a d:I→ℝ)
    (source:∀i,(e i).source⊆(C.room i:Set Q))
    (target:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
    (start:∀i,a i<d i)
    (closed:∀i b,d i≤b→IsClosed ((e i).symm '' (Ici b×ˢ(univ:Set (Y i)))))
    (cofinal:∀i,∃b,C.start i≤b ∧ (C.above i b:Set Q)⊆(e i).symm '' (Ioi (d i)×ˢ(univ:Set (Y i)))) :
    ∃ K:ActualGraphNativeLogClockCollars Q I,
      K.start=d ∧ (∀i,(K.room i:Set Q)=(e i).source) ∧
      ∀i,K.depth i=fun q=>(e i q).1 := by
  classical
  let room (i:I):Opens Q:=⟨(e i).source,(e i).open_source⟩
  let depth (i:I)(q:Q):ℝ:=(e i q).1
  have fit (i:I) (A:Set ℝ) (aA:A⊆Ioi (a i)) : A×ˢ(univ:Set (Y i))⊆(e i).target := by
    rw [target]
    exact fun _ H=>⟨aA H.1,H.2⟩
  have newOpen (i:I) : IsOpen ((room i:Set Q)∩(depth i) ⁻¹' Ioi (d i)):=
    (e i).continuousOn.fst.isOpen_inter_preimage (e i).open_source isOpen_Ioi
  let b (i:I):ℝ:=(cofinal i).choose
  have hb (i:I):C.start i≤b i ∧ (C.above i (b i):Set Q)⊆(e i).symm '' (Ioi (d i)×ˢ(univ:Set (Y i))):=
    (cofinal i).choose_spec
  refine ⟨{
    room:=room
    depth:=depth
    start:=d
    continuousDepth:=fun i=>(e i).continuousOn.fst
    separate:=fun i j hn=>(C.separate i j hn).mono (source i) (source j)
    closedHigh:=?_
    compactSlab:=?_
    initialComplement:=?_ },rfl,fun _=>rfl,fun _=>rfl⟩
  · intro i x dx
    have f:=fit i (Ici x) (fun _ h=>(start i).trans_le (dx.trans h))
    change IsClosed ((e i).source∩(fun q=>(e i q).1) ⁻¹' Ici x)
    rw [c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (e i) _ f]
    exact closed i x dx
  · intro i x _
    have f:=fit i (Icc (d i) x) (fun _ h=>(start i).trans_le h.1)
    change IsCompact ((e i).source∩(fun q=>(e i q).1) ⁻¹' Icc (d i) x)
    rw [c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (e i) _ f]
    exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((e i).symm.continuousOn.mono f)
  · refine (c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C b
      (fun i=>(hb i).1)).of_isClosed_subset (isOpen_iUnion newOpen).isClosed_compl ?_
    intro q hnew hold
    obtain ⟨i,hi⟩:=mem_iUnion.mp hold
    have f:=fit i (Ioi (d i)) (fun _ h=>(start i).trans h)
    have hi':q∈(e i).symm '' (Ioi (d i)×ˢ(univ:Set (Y i))):=(hb i).2 hi
    rw [←c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (e i) _ f] at hi'
    exact hnew (mem_iUnion.mpr ⟨i,hi'⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth
#print axioms EMClassification.Tod4.c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse
#print axioms EMClassification.Tod4.c30rTod5_cofinal_replacements_in_the_same_disjoint_original_rooms_pay_their_own_whole_native_log_clock_book
