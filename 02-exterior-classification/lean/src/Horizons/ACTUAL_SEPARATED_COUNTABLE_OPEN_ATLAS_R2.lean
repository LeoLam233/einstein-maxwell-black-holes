import Mathlib.Topology.Bases
open Set Function Topology
namespace EMClassification
noncomputable section
variable {X I : Type*} [TopologicalSpace X] [Countable I]

theorem original_actual_labeled_countable_open_atlas_second_countable
    (V : I → Set X) (hv : ∀ i, IsOpen (V i))
    (hCover : ∀ x : X, ∃ i, x ∈ V i)
    (hSC : ∀ i, SecondCountableTopology ↥(V i)) :
    SecondCountableTopology X := by
  let _ : ∀ i, SecondCountableTopology ↥(V i) := hSC
  let f : (Σ i : I, ↥(V i)) → X := fun x => x.2.1
  have hf : Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := hCover x
    exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩
  have hCont : Continuous f := continuous_def.mpr (fun U hU => by
    rw [isOpen_sigma_iff]
    intro i
    exact hU.preimage continuous_subtype_val)
  have hOpen : IsOpenMap f := by
    intro U hU
    have hPiece : ∀ i : I, IsOpen ((fun x : ↥(V i) => (⟨i,x⟩ : Σ j : I, ↥(V j))) ⁻¹' U) :=
      fun i => hU.preimage continuous_sigmaMk
    have hEq : f '' U = ⋃ i : I, Subtype.val '' ((fun x : ↥(V i) => (⟨i,x⟩ : Σ j : I, ↥(V j))) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨i,z⟩,hz,rfl⟩
        exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩
      · intro hx
        obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
        exact ⟨⟨i,z⟩,hz,rfl⟩
    rw [hEq]
    exact isOpen_iUnion (fun i => (hv i).isOpenEmbedding_subtypeVal.isOpenMap _ (hPiece i))
  exact IsOpenQuotientMap.secondCountableTopology ⟨hf,hCont,hOpen⟩

end
end EMClassification
#print axioms EMClassification.original_actual_labeled_countable_open_atlas_second_countable