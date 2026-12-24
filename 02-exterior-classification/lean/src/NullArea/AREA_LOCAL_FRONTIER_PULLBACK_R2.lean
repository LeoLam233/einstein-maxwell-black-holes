import NULL_AREA_ACTUAL_BOX_R3

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- The graph-box boundary is the original physical frontier, not
merely the frontier of a new end representative. Continuity and
openness of the actual chart on the box justify both transfers. -/
theorem localOpen_frontier_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {B : Set X} {Q : Set Y}
    (hB : IsOpen B) (hQ : IsOpen Q) (hf : ContinuousOn f B)
    (hfopen : ∀ U ⊆ B, IsOpen U → IsOpen (f '' U))
    {x : X} (hx : x ∈ B) :
    x ∈ frontier (B ∩ f ⁻¹' Q) ↔ f x ∈ frontier Q := by
  have hO : IsOpen (B ∩ f ⁻¹' Q) := hf.isOpen_inter_preimage hB hQ
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply mem_closure_iff_nhds.mpr
      intro V hV
      obtain ⟨W,hWV,hWo,hxW⟩ := mem_nhds_iff.mp hV
      have hU : IsOpen (B ∩ f ⁻¹' W) := hf.isOpen_inter_preimage hB hWo
      obtain ⟨y,hyW,hyQ⟩ := mem_closure_iff_nhds.mp h.1 (B ∩ f ⁻¹' W)
        (hU.mem_nhds ⟨hx,hxW⟩)
      exact ⟨f y,hWV hyW.2,hyQ.2⟩
    · intro hfx
      apply h.2
      exact hO.interior_eq.symm ▸ ⟨hx,hQ.interior_eq ▸ hfx⟩
  · intro h
    refine ⟨?_,?_⟩
    · apply mem_closure_iff_nhds.mpr
      intro V hV
      obtain ⟨U,hUV,hUo,hxU⟩ := mem_nhds_iff.mp hV
      have hW : IsOpen (f '' (U ∩ B)) := hfopen _ inter_subset_right (hUo.inter hB)
      obtain ⟨p,hp,hpQ⟩ := mem_closure_iff_nhds.mp h.1 (f '' (U ∩ B))
        (hW.mem_nhds ⟨x,⟨hxU,hx⟩,rfl⟩)
      obtain ⟨y,hy,rfl⟩ := hp
      exact ⟨y,hUV hy.1,hy.2,hpQ⟩
    · intro hfx
      have hh : x ∈ B ∩ f ⁻¹' Q := hO.interior_eq ▸ hfx
      exact h.2 (hQ.interior_eq.symm ▸ hh.2)

end EMClassification

#print axioms EMClassification.localOpen_frontier_pullback
