import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Bases

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Two local projection inverses agree in a whole physical
neighbourhood when, and only as used here, their source
centres are the same original point of the thickening. Equal
ambient projected centres alone would not prove the claim. -/
theorem actualS1_two_inverse_rooms_agree_in_the_same_source_overlap
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (π : X→M) (A B : OpenPartialHomeomorph X M) (x : X)
    (X : x∈A.source∩B.source) (Aπ : EqOn π A A.source) (Bπ : EqOn π B B.source) :
    ∃ V : Set M,IsOpen V ∧ π x∈V ∧
      V⊆A.target∩B.target ∧
      MapsTo A.symm V (A.source∩B.source) ∧
      EqOn A.symm B.symm V := by
  let V := A '' (A.source∩B.source)
  have Op : IsOpen V := A.isOpen_image_of_subset_source (A.open_source.inter B.open_source) inter_subset_left
  have center : π x∈V := ⟨x,X,(Aπ X.1).symm⟩
  refine ⟨V,Op,center,?_,?_,?_⟩
  · rintro _ ⟨y,Y,rfl⟩
    exact ⟨A.map_source Y.1,((Bπ Y.2).symm.trans (Aπ Y.1)) ▸ B.map_source Y.2⟩
  · rintro _ ⟨y,Y,rfl⟩
    rwa [A.left_inv Y.1]
  · rintro _ ⟨y,Y,rfl⟩
    rw [A.left_inv Y.1,←Aπ Y.1,Bπ Y.2,B.left_inv Y.2]

/-- Thus a native local average may read a genuine function
on the separated source rather than forcing it to descend
through the noninjective ambient projection. -/
theorem actualS1_same_source_scalar_has_compatible_original_local_inverse_reads
    {X M R : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (π : X→M) (A B : OpenPartialHomeomorph X M) (x : X) (h : X→R)
    (X : x∈A.source∩B.source) (Aπ : EqOn π A A.source) (Bπ : EqOn π B B.source) :
    (h∘A.symm)=ᶠ[𝓝 (π x)](h∘B.symm) := by
  obtain ⟨V,Vo,πV,_,_,E⟩ := actualS1_two_inverse_rooms_agree_in_the_same_source_overlap π A B x X Aπ Bπ
  exact (Vo.eventually_mem πV).mono (fun y Y=>congrArg h (E Y))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_inverse_rooms_agree_in_the_same_source_overlap
#print axioms EMClassification.Tod4.actualS1_same_source_scalar_has_compatible_original_local_inverse_reads
