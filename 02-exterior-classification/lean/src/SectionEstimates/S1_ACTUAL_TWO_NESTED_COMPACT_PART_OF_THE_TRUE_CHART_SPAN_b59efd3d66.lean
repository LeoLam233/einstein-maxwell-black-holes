import TOD4_TOD5_S1_ACTUAL_THE_SPAN_OF_THE_REAL_LOCAL_SHORT_QUOTIENT_CHARTS_IS_LOCALLY_COMPACT_BEFORE_ANY_SMOOTH_TRANSITION_ESTIMATE_R2
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

private theorem actualS1_compact_inside_open_has_a_true_intermediate_compact_neighborhood
    {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (K V : Set Y) (KC : IsCompact K) (VO : IsOpen V) (KV : K⊆V) :
    ∃ L : Set Y,IsCompact L∧K⊆interior L∧L⊆V := by
  classical
  have step (y : K) : ∃ W : Set Y,IsCompact W∧y.val∈interior W∧W⊆V :=
    exists_compact_subset VO (KV y.property)
  choose W WC WN WV using step
  obtain ⟨J,cover⟩ := KC.elim_finite_subcover (fun y=>interior (W y)) (fun _=>isOpen_interior)
    (fun y yy=>mem_iUnion.mpr ⟨⟨y,yy⟩,WN ⟨y,yy⟩⟩)
  let I := {y : K // y∈J}
  let L : Set Y := ⋃ j : I,W j.val
  have LC : IsCompact L := isCompact_iUnion (fun j : I=>WC j.val)
  refine ⟨L,LC,?_,?_⟩
  · intro y yy
    obtain ⟨j,H⟩ := mem_iUnion.mp (cover yy)
    obtain ⟨jJ,jy⟩ := mem_iUnion.mp H
    exact interior_mono (subset_iUnion (fun i : I=>W i.val) ⟨j,jJ⟩) jy
  · intro y yy
    obtain ⟨j,jy⟩ := mem_iUnion.mp yy
    exact WV j.val jy

/-- Both shrinkings are in the existing short transverse quotient.
Local compactness is obtained before committing to a smooth atlas.
The annulus between the two closed neighborhoods is kept to do
the inward convolution across the smaller artificial rim. -/
theorem actualS1_two_true_nested_compact_short_cores_inside_any_open_native_buffer
    {X I : Type*} [TopologicalSpace X] [T2Space X]
    (e : I→OpenPartialHomeomorph X SpaceModel) (K V : Set X)
    (KC : IsCompact K) (KN : K.Nonempty) (VO : IsOpen V)
    (KV : K⊆V) (KO : K⊆⋃ i,(e i).source) :
    ∃ L L' : Set X,IsCompact L∧IsCompact L'∧K⊆interior L∧L⊆interior L'∧L'⊆V := by
  let O : Set X := ⋃ i,(e i).source
  have OO : IsOpen O := isOpen_iUnion (fun i=>(e i).open_source)
  have ON : O.Nonempty := KN.mono KO
  obtain ⟨_,_,lc,_⟩ :=
    actualS1_true_open_span_of_native_short_charts_is_locally_compact_without_an_independent_smooth_transition_hypothesis
      e O rfl ON
  let _ : LocallyCompactSpace O := lc
  let j : O→X := Subtype.val
  let K' := j ⁻¹' K
  let V' := j ⁻¹' V
  have jK : j '' K'=K := by
    ext y
    constructor
    · rintro ⟨q,qK,rfl⟩; exact qK
    · intro h; exact ⟨⟨y,KO h⟩,h,rfl⟩
  have CK : IsCompact K' := (Subtype.isCompact_iff).2 (jK.symm ▸ KC)
  obtain ⟨D',DC,DN,DV⟩ := actualS1_compact_inside_open_has_a_true_intermediate_compact_neighborhood
    K' V' CK (VO.preimage continuous_subtype_val) (fun _ h=>KV h)
  obtain ⟨D,C,IN,ID⟩ := actualS1_compact_inside_open_has_a_true_intermediate_compact_neighborhood
    K' (interior D') CK isOpen_interior DN
  have imageInterior (W : Set O) : j '' interior W⊆interior (j '' W) := by
    intro y Y
    apply mem_interior_iff_mem_nhds.mpr
    have op : IsOpen (j '' interior W) :=
      OO.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    exact Filter.mem_of_superset (op.mem_nhds Y) (image_mono interior_subset)
  refine ⟨j '' D,j '' D',C.image continuous_subtype_val,DC.image continuous_subtype_val,
    ?_,(image_mono ID).trans (imageInterior D'),?_⟩
  · rw [←jK]
    exact (image_mono IN).trans (imageInterior D)
  · rintro y ⟨q,qD,rfl⟩
    exact DV qD

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_true_nested_compact_short_cores_inside_any_open_native_buffer
