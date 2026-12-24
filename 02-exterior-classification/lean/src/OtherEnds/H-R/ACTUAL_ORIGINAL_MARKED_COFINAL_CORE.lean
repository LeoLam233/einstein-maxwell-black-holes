import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_ANNULUS
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An explicit interface for the original text's finite-end
compact-core decomposition. This is not silently recovered from
the weaker plain subset coverage fields in ClassificationInput. -/
def ClassificationInput.OriginalMarkedCofinalCore (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∃ c : Fin H.endCount → ℝ, (∀ i, (H.finiteEnds i).R₀ < c i) ∧
    IsCompact (closure (range H.cut.inclusion) \ ⋃ i, endTail (H.finiteEnds i).ι (c i))

/-- One cofinal compact decomposition pays all later truncations.
Its new pieces are the same finite actual Cartesian closed annuli,
not collars of the desired DOC ends. -/
theorem ClassificationInput.original_marked_cofinal_core_extends_to_all_later_cutoffs
    (H : ClassificationInput (M:=M) (S:=S)) (h : H.OriginalMarkedCofinalCore) :
    ∃ c : Fin H.endCount → ℝ, (∀ i, (H.finiteEnds i).R₀ < c i) ∧
      ∀ b : Fin H.endCount → ℝ, (∀ i, c i ≤ b i) →
        IsCompact (closure (range H.cut.inclusion) \ ⋃ i, endTail (H.finiteEnds i).ι (b i)) := by
  obtain ⟨c,hc,hK⟩ := h
  refine ⟨c,hc,?_⟩
  intro b hb
  let C := closure (range H.cut.inclusion)
  let K := C \ ⋃ i, endTail (H.finiteEnds i).ι (c i)
  let U := fun i : Fin H.endCount =>
    (H.finiteEnds i).ι '' {x : SpaceModel | c i ≤ ‖x‖ ∧ ‖x‖ ≤ b i}
  have hU (i : Fin H.endCount) : IsCompact (U i) :=
    (H.other_end_actualAFAnnulus_compactImages (H.finiteEnds i) (B:=b i) (hc i)).2.1
  have hEq : C \ (⋃ i, endTail (H.finiteEnds i).ι (b i)) =
      K ∪ ⋃ i, U i := by
    ext p
    constructor
    · intro hp
      by_cases h : p ∈ ⋃ i, endTail (H.finiteEnds i).ι (c i)
      · obtain ⟨i,x,hx,hEq⟩ := mem_iUnion.mp h
        have hB : ‖x‖ ≤ b i := by
          by_contra! hh
          exact hp.2 (mem_iUnion.mpr ⟨i,x,hh,hEq⟩)
        exact Or.inr (mem_iUnion.mpr ⟨i,x,⟨hx.le,hB⟩,hEq⟩)
      · exact Or.inl ⟨hp.1,h⟩
    · rintro (hp|hp)
      · refine ⟨hp.1,?_⟩
        intro h
        obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp h
        exact hp.2 (mem_iUnion.mpr ⟨i,x,(hb i).trans_lt hx,he⟩)
      · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hp
        have hX : (H.finiteEnds i).R₀ < ‖x‖ := (hc i).trans_le hx.1
        refine ⟨subset_closure ⟨(H.finiteEnds i).cutChart x,((H.finiteEnds i).sameCut hX).symm⟩,?_⟩
        intro h
        obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp h
        by_cases hij : j = i
        · subst j
          have hy' : (H.finiteEnds i).R₀ < ‖y‖ := (hc i).trans ((hb i).trans_lt hy)
          have hxy := (H.finiteEnds i).embedded.injective
            (show (H.finiteEnds i).ι (⟨y,hy'⟩ : {u : SpaceModel // (H.finiteEnds i).R₀ < ‖u‖}).val =
              (H.finiteEnds i).ι (⟨x,hX⟩ : {u : SpaceModel // (H.finiteEnds i).R₀ < ‖u‖}).val from he)
          have hyx : y = x := congrArg Subtype.val hxy
          exact (not_le_of_gt (hyx ▸ hy)) hx.2
        · have hy' : (H.finiteEnds j).R₀ < ‖y‖ := (hc j).trans ((hb j).trans_lt hy)
          exact Set.disjoint_left.mp (H.end_tails_disjoint hij) ⟨y,hy',he⟩ ⟨x,hX,rfl⟩
  rw [hEq]
  exact hK.union (isCompact_iUnion hU)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_marked_cofinal_core_extends_to_all_later_cutoffs

