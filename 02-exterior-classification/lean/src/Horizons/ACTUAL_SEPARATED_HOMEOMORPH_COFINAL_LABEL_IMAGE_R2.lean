import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_homeomorph_image_mem_nhds
    (f : X ≃ₜ X) (p : X) (U : Set X) (hU : U ∈ 𝓝 p) :
    f '' U ∈ 𝓝 (f p) := by
  have h : f.symm ⁻¹' U ∈ 𝓝 (f p) := f.symm.continuous.continuousAt.tendsto
    (by rwa [f.symm_apply_apply])
  exact Filter.mem_of_superset h (fun x hx =>
    ⟨f.symm x, hx, f.apply_symm_apply x⟩)

theorem original_actual_homeomorph_carries_preconnected_refinement
    (f : X ≃ₜ X) (p : X) (C : Set X)
    (h : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (C ∩ V))
    (U : Set X) (hU : U ∈ 𝓝 (f p)) :
    ∃ V ∈ 𝓝 (f p), V ⊆ U ∧ IsPreconnected ((f '' C) ∩ V) := by
  obtain ⟨W,hW,hWU,hWC⟩ := h (f ⁻¹' U) (f.continuous.continuousAt.tendsto hU)
  refine ⟨f '' W,original_actual_homeomorph_image_mem_nhds f p W hW,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hWU hx
  · have hEq : (f '' C) ∩ (f '' W) = f '' (C ∩ W) := by
      ext y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,⟨z,hz,hzx⟩⟩
        exact ⟨x,⟨hx,f.injective hzx ▸ hz⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
    rw [hEq]
    exact hWC.image f f.continuous.continuousOn

end
end EMClassification
#print axioms EMClassification.original_actual_homeomorph_image_mem_nhds
#print axioms EMClassification.original_actual_homeomorph_carries_preconnected_refinement