import TOD6_OTHER_END_ACTUAL_COMPACT_TWO_LABEL_TAIL_LIMIT_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X I : Type*} [TopologicalSpace X]

/-- The connected far tail of one original marking cannot move between
disjoint physical end labels once outside the compact core. -/
theorem other_end_connected_physical_tail_lies_in_one_disjoint_actual_site
    (T : Set X) (hC : IsPreconnected T) (hN : T.Nonempty) (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hD : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hCov : T ⊆ ⋃ i, U i) : ∃ i, T ⊆ U i := by
  obtain ⟨p,hp⟩ := hN
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov hp)
  let V := ⋃ (j : {j : I // j ≠ i}), U j.val
  have hVo : IsOpen V := isOpen_iUnion (fun j => ho j.val)
  have hDis : Disjoint (U i) V := by
    rw [Set.disjoint_left]
    intro q hq hV
    obtain ⟨j,hj⟩ := mem_iUnion.mp hV
    exact Set.disjoint_left.mp (hD (Ne.symm j.property)) hq hj
  have hSub : T ⊆ U i ∪ V := by
    intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCov hq)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  rcases hC.subset_or_subset (ho i) hVo hDis hSub with ht|ht
  · exact ⟨i,ht⟩
  · exact False.elim (Set.disjoint_left.mp hDis hi (ht hp))

end
end EMClassification
#print axioms EMClassification.other_end_connected_physical_tail_lies_in_one_disjoint_actual_site

