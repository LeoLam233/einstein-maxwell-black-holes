import TOD6_HORIZON_ACTUAL_SEPARATED_HOMEOMORPH_COFINAL_LABEL_IMAGE_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_homeomorph_map_side_filter
    (f : X ≃ₜ X) (p : X) (C : Set X) :
    Filter.map f (𝓝[C] p) = 𝓝[f '' C] (f p) := by
  apply le_antisymm
  · intro U hU
    change f ⁻¹' U ∈ 𝓝[C] p
    obtain ⟨V,hV,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨f ⁻¹' V,f.continuous.continuousAt.tendsto hV,?_⟩
    rintro x ⟨hxV,hxC⟩
    exact hSub ⟨hxV,⟨x,hxC,rfl⟩⟩
  · intro U hU
    change f ⁻¹' U ∈ 𝓝[C] p at hU
    obtain ⟨V,hV,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨f '' V,original_actual_homeomorph_image_mem_nhds f p V hV,?_⟩
    rintro _ ⟨⟨x,hx,rfl⟩,⟨z,hz,hzx⟩⟩
    exact hSub ⟨hx,f.injective hzx ▸ hz⟩

theorem original_actual_homeomorph_sends_side_to_ambient_closure
    (f : X ≃ₜ X) (p : X) (C : Set X) (h : p ∈ closure C) :
    f p ∈ closure (f '' C) := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨x,hx,hxC⟩ := mem_closure_iff_nhds.mp h (f ⁻¹' U) (f.continuous.continuousAt.tendsto hU)
  exact ⟨f x,hx,x,hxC,rfl⟩

end
end EMClassification
#print axioms EMClassification.original_actual_homeomorph_map_side_filter
#print axioms EMClassification.original_actual_homeomorph_sends_side_to_ambient_closure