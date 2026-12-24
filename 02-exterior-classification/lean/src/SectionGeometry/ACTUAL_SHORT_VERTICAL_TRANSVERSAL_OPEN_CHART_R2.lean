import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_NO_GLOBAL_FLOW
import DOC_ACTUAL_FLOWBOX_FIXED_SLICE_CHART

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A single actual local transverse slice is an open chart of the
short-flow quotient. The open image is supplied by the genuinely
existing time box, not a global saturation or a complete action. -/
theorem actualS1_original_short_vertical_transverse_slice_open_embedding
    {M Q F : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace F]
    (π : M→Q) (P : IsOpenQuotientMap π)
    (e : OpenPartialHomeomorph (ℝ×F) M)
    (I : Set ℝ) (V : Set F) (Io : IsOpen I) (Vo : IsOpen V) (ITo : I×ˢV⊆e.source)
    (t : ℝ) (T : t∈I)
    (same : ∀ s∈I,∀ y∈V,π (e (s,y))=π (e (t,y)))
    (inj : ∀ y∈V,∀ z∈V,π (e (t,y))=π (e (t,z))→y=z) :
    Topology.IsOpenEmbedding (fun y : V=>π (e (t,y.val))) := by
  let f := fun y : V=>π (e (t,y.val))
  have fC : Continuous f := by
    apply P.continuous.comp
    apply continuousOn_univ.mp
    exact e.continuousOn.comp ((continuous_const.prodMk continuous_subtype_val).continuousOn)
      (fun y _=>ITo ⟨T,y.property⟩)
  have fi : Injective f := fun a b H=>Subtype.ext (inj a.val a.property b.val b.property H)
  have fO : IsOpenMap f := by
    intro D Do
    let A := (Subtype.val : V→F) '' D
    have AO : IsOpen A := Vo.isOpenMap_subtype_val _ Do
    have AV : A⊆V := fun _ V' => by obtain ⟨y,_,rfl⟩:=V'; exact y.property
    have WO : IsOpen (e '' (I×ˢA)) :=
      e.isOpen_image_of_subset_source (Io.prod AO) (fun _ H=>ITo ⟨H.1,AV H.2⟩)
    have Eq : f '' D=π '' (e '' (I×ˢA)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨y,Y,rfl⟩
        exact ⟨e (t,y.val),⟨(t,y.val),⟨T,⟨y,Y,rfl⟩⟩,rfl⟩,rfl⟩
      · rintro _ ⟨w,⟨⟨s,_⟩,⟨S,⟨y,Y,rfl⟩⟩,rfl⟩,rfl⟩
        exact ⟨y,Y,(same s S y.val y.property).symm⟩
    exact Eq.symm ▸ P.isOpenMap _ WO
  exact Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨fC,fi,fO⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_short_vertical_transverse_slice_open_embedding
