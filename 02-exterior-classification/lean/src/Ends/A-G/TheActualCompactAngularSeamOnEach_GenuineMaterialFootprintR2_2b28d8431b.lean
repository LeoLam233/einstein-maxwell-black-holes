import C30RSeatEndsTheActualPartlyMissingBoundaryOfTheOriginalSignedDegreeSectionOwnsItsTwoCompletedArmsAndAUniformLorentzNormalSquareOverTheEntireInvariantMiddle
open Filter Set Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- The entire closed overlap of the shrunken arm and the middle, on the
*same* arm label space.  The open observer footprint consists exactly of the
attained labels whose unique, registered original material base lies in O. -/
theorem the_closed_angular_transition_inside_one_genuine_arm_is_compact_and_wholly_contained_in_the_open_preimage_of_the_actual_observer_under_the_original_registered_footpoint
    {E X Q:Type*}[TopologicalSpace E][TopologicalSpace X][TopologicalSpace Q]
    (c U V:Set E)(vc:V⊆c)(uo:IsOpen U)(b:U→X)(bc:Continuous b)(q:X→Q)(qc:Continuous q)
    (A W:Set ↥c)(ac:IsCompact (closure A))(av:closure A⊆Subtype.val ⁻¹' V)
    (wu:closure W⊆Subtype.val ⁻¹' U)(L:Set X)
    (read:∀m:X,m∈L↔∃z:↥c,z∈closure W ∧ ∃h:z.val∈U,b ⟨z.val,h⟩=m)
    (O:Set Q)(oo:IsOpen O)(ol:q '' L⊆O):
    let w:↥V→↥c:=fun y=>⟨y.val,vc y.property⟩
    let K:Set ↥V:=w ⁻¹' (closure A∩closure W)
    let D:Set ↥V:={y|∃h:y.val∈U,q (b ⟨y.val,h⟩)∈O}
    IsCompact K ∧ IsOpen D ∧ K⊆D ∧
      (∀y:↥V,w y∈A→w y∈W→y∈K) ∧
      (∀y:↥V,y.val∉U→y∉D):=by
  classical
  intro w K D
  let Z:=closure A∩closure W
  have zc:IsCompact Z:=ac.inter_right isClosed_closure
  letI :CompactSpace ↥Z:=isCompact_iff_compactSpace.mp zc
  let lift:↥Z→↥V:=fun x=>⟨x.val.val,av x.property.1⟩
  have cont:Continuous lift:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have rangeEq:Set.range lift=K:=by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hy
      exact ⟨⟨w y,hy⟩,Subtype.ext rfl⟩
  have openQ:IsOpen ((q∘b) ⁻¹' O):=oo.preimage (qc.comp bc)
  let EV:Set E:=(Subtype.val:U→E) '' ((q∘b) ⁻¹' O)
  have ev:IsOpen EV:=uo.isOpenEmbedding_subtypeVal.isOpenMap _ openQ
  have de:D=(Subtype.val:↥V→E) ⁻¹' EV:=by
    ext y
    constructor
    · rintro ⟨h,hy⟩
      exact ⟨⟨y.val,h⟩,hy,rfl⟩
    · rintro ⟨u,hy,e⟩
      have hu:y.val∈U:=e ▸ u.property
      have uu:u=⟨y.val,hu⟩:=Subtype.ext e
      exact ⟨hu,show q (b ⟨y.val,hu⟩)∈O from uu ▸ hy⟩
  refine ⟨rangeEq ▸ isCompact_range cont,de ▸ ev.preimage continuous_subtype_val,?_,?_,?_⟩
  · intro y hy
    have hyw:w y∈closure W:=hy.2
    have hu:y.val∈U:=wu hyw
    have mem:b ⟨y.val,hu⟩∈L:=(read _).mpr ⟨w y,hyw,hu,rfl⟩
    exact ⟨hu,ol ⟨_,mem,rfl⟩⟩
  · exact fun y ha hw=>⟨subset_closure ha,subset_closure hw⟩
  · rintro y no ⟨yes,_⟩;exact no yes
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_closed_angular_transition_inside_one_genuine_arm_is_compact_and_wholly_contained_in_the_open_preimage_of_the_actual_observer_under_the_original_registered_footpoint
