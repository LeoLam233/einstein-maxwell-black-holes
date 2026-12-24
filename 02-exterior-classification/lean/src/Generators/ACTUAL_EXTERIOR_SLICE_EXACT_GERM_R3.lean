import TOD6_HORIZON_GENERATOR_ACTUAL_SECTION_RELATIVELY_CLOSED
import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import Mathlib.Topology.Homeomorph.Lemmas

open Set Function Topology
open scoped Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

private theorem horizon_subtype_embedding {X : Type*} [TopologicalSpace X] (U : Set X) :
    IsEmbedding (Subtype.val : U → X) :=
  ⟨Topology.IsInducing.subtypeVal, Subtype.val_injective⟩

/-- The actual exterior part of the original embedded cut carries
    the genuine topology of its open cut-domain restriction. -/
theorem ClassificationInput.original_cut_in_exterior_locallyConnected
    (H : ClassificationInput (M:=M) (S:=S)) :
    LocallyConnectedSpace H.cutInExterior := by
  let j := H.cut.inclusion
  let D : Set S := j ⁻¹' H.outside
  have hD : IsOpen D := H.actualOutside_isOpen.preimage H.cut.embedding.continuous
  let _ : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace SpaceModel S
  let _ : LocallyConnectedSpace D := hD.locallyConnectedSpace
  let f : D → H.cutInExterior := fun y => ⟨⟨j y.val,y.property⟩,⟨y.val,rfl⟩⟩
  let v (q : H.cutInExterior) : M := q.val.val
  have hv : IsEmbedding v := (horizon_subtype_embedding H.outside).comp (horizon_subtype_embedding H.cutInExterior)
  have hf : IsEmbedding f := hv.of_comp_iff.mp (H.cut.embedding.comp (horizon_subtype_embedding D))
  have hSurj : Function.Surjective f := by
    intro q
    obtain ⟨y,he⟩ := (show q.val.val ∈ range j from q.property)
    have hy : y ∈ D := by change j y ∈ H.outside; rw [he]; exact q.val.property
    exact ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext he)⟩
  exact (hf.toHomeomorphOfSurjective hSurj).symm.locallyConnectedSpace

/-- The original S₀ component and the original embedded cut have
    identical ambient germs at each point of S₀ in D∞. This is what
    lets the tube's local implicit height chart describe the same S₀. -/
theorem ClassificationInput.original_exterior_slice_component_exact_germ
    (H : ClassificationInput (M:=M) (S:=S)) (x q : H.cutInExterior)
    (hq : q ∈ connectedComponent x) :
    ∃ U : Set M, IsOpen U ∧ q.val.val ∈ U ∧
      EqOn (fun p => p ∈ Subtype.val '' H.actualExteriorSectionComponent x)
        (fun p => p ∈ range H.cut.inclusion) U := by
  let _ : LocallyConnectedSpace H.cutInExterior := H.original_cut_in_exterior_locallyConnected
  let v (z : H.cutInExterior) : M := z.val.val
  have hv : IsEmbedding v := (horizon_subtype_embedding H.outside).comp (horizon_subtype_embedding H.cutInExterior)
  have hO : IsOpen (connectedComponent x) := isOpen_connectedComponent
  obtain ⟨W,hW,hEq⟩ := hv.isInducing.isOpen_iff.mp hO
  let U := W ∩ H.outside
  have hU : IsOpen U := hW.inter H.actualOutside_isOpen
  have hqW : q.val.val ∈ W := by
    change q ∈ v ⁻¹' W
    rwa [hEq]
  refine ⟨U,hU,⟨hqW,q.val.property⟩,?_⟩
  intro p hp
  apply propext
  constructor
  · rintro ⟨_,⟨z,_,rfl⟩,rfl⟩
    exact z.property
  · intro hpCut
    let u : H.cutInExterior := ⟨⟨p,hp.2⟩,hpCut⟩
    have hu : u ∈ connectedComponent x := by
      rw [←hEq]
      exact hp.1
    exact ⟨u.val,⟨u,hu,rfl⟩,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_in_exterior_locallyConnected
#print axioms EMClassification.ClassificationInput.original_exterior_slice_component_exact_germ