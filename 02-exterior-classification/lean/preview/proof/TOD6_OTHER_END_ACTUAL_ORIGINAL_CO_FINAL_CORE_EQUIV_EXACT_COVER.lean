import TOD6_OTHER_END_ACTUAL_ORIGINAL_MARKED_COFINAL_CORE
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Equivalent presentation of the compact-core interface: a
compact residual piece plus genuine cofinal open marked tails,
with the residual piece disjoint from those tails. This deliberately
does not assert the current weaker original initial cover to have
that missing disjoint-core property. -/
theorem ClassificationInput.original_marked_cofinal_core_iff_exact_disjoint_cover
    (H : ClassificationInput (M:=M) (S:=S)) :
    H.OriginalMarkedCofinalCore ↔
      ∃ (c : Fin H.endCount → ℝ) (K : Set M), IsCompact K ∧
        (∀ i, (H.finiteEnds i).R₀ < c i) ∧
        closure (range H.cut.inclusion) = K ∪ ⋃ i, endTail (H.finiteEnds i).ι (c i) ∧
        Disjoint K (⋃ i, endTail (H.finiteEnds i).ι (c i)) := by
  constructor
  · rintro ⟨c,hc,hK⟩
    let T := ⋃ i, endTail (H.finiteEnds i).ι (c i)
    let U := closure (range H.cut.inclusion)
    have hSub : T ⊆ U := by
      intro p hp
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hp
      have hs := (H.finiteEnds i).sameCut ((hc i).trans hx)
      exact subset_closure ⟨(H.finiteEnds i).cutChart x,hs.symm⟩
    refine ⟨c,U \ T,hK,hc,?_,Set.disjoint_left.mpr fun _ hu ht => hu.2 ht⟩
    change U = (U \ T) ∪ T
    ext p
    exact ⟨fun hp => by
      by_cases ht : p ∈ T
      · exact Or.inr ht
      · exact Or.inl ⟨hp,ht⟩,
      fun h => h.elim (fun hu => hu.1) (fun ht => hSub ht)⟩
  · rintro ⟨c,K,hK,hc,hCover,hDis⟩
    refine ⟨c,hc,?_⟩
    rw [hCover]
    have hEq : (K ∪ ⋃ i, endTail (H.finiteEnds i).ι (c i)) \
        (⋃ i, endTail (H.finiteEnds i).ι (c i)) = K := by
      ext x
      constructor
      · rintro ⟨hx,hn⟩
        exact hx.elim id (fun ht => (hn ht).elim)
      · exact fun h => ⟨Or.inl h,Set.disjoint_left.mp hDis h⟩
    rwa [hEq]

end EMClassification
#print axioms EMClassification.ClassificationInput.original_marked_cofinal_core_iff_exact_disjoint_cover

