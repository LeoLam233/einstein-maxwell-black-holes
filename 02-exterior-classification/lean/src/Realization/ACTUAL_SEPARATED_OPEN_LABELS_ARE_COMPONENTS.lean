import DOC_ACTUAL_TOPOLOGICAL_END_NESTED_TAILS_R2

/-! Genuine disjoint open pieces of an actual compact complement, when
preconnected and nonempty, are its actual connected components. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem actual_disjoint_open_preconnected_labels_are_components
    {X I:Type*} [TopologicalSpace X] (D:Set X) (C:I→Set X)
    (Op:∀i,IsOpen (C i)) (Co:∀i,IsPreconnected (C i))
    (ne:∀i,(C i).Nonempty) (sub:∀i,C i⊆D)
    (cover:∀x∈D,∃i,x∈C i) (dis:∀i j,i≠j→Disjoint (C i) (C j)) :
    ∀i,∃x∈D,C i=connectedComponentIn D x := by
  classical
  intro i
  obtain ⟨x,X⟩:=ne i
  have xD := sub i X
  let S:=connectedComponentIn D x
  let W:=⋃j:{j:I // j≠i},C j.val
  have Wo : IsOpen W:=isOpen_iUnion (fun j=>Op j.val)
  have both : S⊆C i ∪ W := by
    intro y Y
    obtain ⟨j,J⟩:=cover y (connectedComponentIn_subset D x Y)
    by_cases E:j=i
    · exact Or.inl (E ▸ J)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,E⟩,J⟩)
  have Lt : C i⊆S:=(Co i).subset_connectedComponentIn X (sub i)
  have disW : Disjoint (C i) W := by
    apply Set.disjoint_left.mpr
    intro y A B
    obtain ⟨j,J⟩:=mem_iUnion.mp B
    exact Set.disjoint_left.mp (dis i j.val (Ne.symm j.property)) A J
  refine ⟨x,xD,Subset.antisymm Lt fun y Y=>?_⟩
  by_contra! N
  have yW : y∈W:=(both Y).resolve_left N
  obtain ⟨z,_,A,B⟩:=isPreconnected_connectedComponentIn (C i) W (Op i) Wo both
    ⟨x,Lt X,X⟩ ⟨y,Y,yW⟩
  exact Set.disjoint_left.mp disW A B

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_disjoint_open_preconnected_labels_are_components
