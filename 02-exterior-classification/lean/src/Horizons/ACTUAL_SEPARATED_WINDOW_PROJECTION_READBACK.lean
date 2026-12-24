import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_WINDOW_HOMEOMORPH

open Set Filter Function
open scoped Topology
namespace EMClassification.OriginalExteriorSideGerm
noncomputable section
variable {M : Type*} [TopologicalSpace M] {sheets : M → Set (Set M)}

theorem side_window_homeomorph_original_closure_reads_point
    (U V : Set M) (hV : ∀ p ∈ closure V∩U, V ∈ sheets p)
    (hMatch : ∀ x ∈ (sideWindow U V : Set (OriginalExteriorSideGerm sheets)),
      x.point ∈ closure V ∧ x.germ = 𝓝[V] x.point) :
    ∃ L : (↥(closure V ∩ U)) ≃ₜ (sideWindow U V : Set (OriginalExteriorSideGerm sheets)), ∀ x, (L.symm x : M) = x.val.point := by
  let W : Set (OriginalExteriorSideGerm sheets) := sideWindow U V
  let f : (↥(closure V ∩ U)) → W := fun x =>
    ⟨sideSection V U hV x,⟨x.property.2,self_mem_nhdsWithin⟩⟩
  let g : W → (↥(closure V ∩ U)) := fun x =>
    ⟨x.val.point,(hMatch x.val x.property).1,x.property.1⟩
  have hf : Continuous f :=
    (section_continuous V U hV).subtype_mk _
  have hg : Continuous g :=
    ((point_continuous (sheets:=sheets)).comp continuous_subtype_val).subtype_mk _
  have hfg : LeftInverse g f := fun x => Subtype.ext rfl
  have hgf : RightInverse g f := by
    intro x
    apply Subtype.ext
    have h := (hMatch x.val x.property).2
    rcases x with ⟨⟨xp,xg,hx⟩,hxW⟩
    change xg = 𝓝[V] xp at h
    unfold f g sideSection
    cases h
    rfl
  exact ⟨⟨⟨f,g,hfg,hgf⟩,hf,hg⟩,fun _ => rfl⟩

end
end EMClassification.OriginalExteriorSideGerm
#print axioms EMClassification.OriginalExteriorSideGerm.side_window_homeomorph_original_closure_reads_point
