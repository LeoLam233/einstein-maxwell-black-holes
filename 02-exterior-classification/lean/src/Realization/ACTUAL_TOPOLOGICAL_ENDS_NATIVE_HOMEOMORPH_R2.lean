import TOD2_REALIZATION_ACTUAL_CO_FINAL_COMPONENTS_EXACT_END_EQUIV_R4

/-! Natural transportation of the literal end inverse system along
the actual marked homeomorphism. Nothing is replaced by an abstract
end-count invariant. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem actual_native_homeo_inverse_preimage_is_forward_image (f:X≃ₜY) (S:Set X) :
    f.symm ⁻¹' S=f '' S := by
  ext y
  constructor
  · intro H
    exact ⟨f.symm y,H,f.apply_symm_apply y⟩
  · rintro ⟨x,H,rfl⟩
    change f.symm (f x)∈S
    rwa [f.symm_apply_apply]

private theorem actual_end_image_component_subset (f:X≃ₜY) (S:Set X) (x:X) (hx:x∈S) :
    f '' connectedComponentIn S x⊆connectedComponentIn (f '' S) (f x) :=
  (isPreconnected_connectedComponentIn.image f f.continuous.continuousOn).subset_connectedComponentIn
    ⟨x,mem_connectedComponentIn hx,rfl⟩
    (image_mono (connectedComponentIn_subset S x))

theorem actual_native_homeo_maps_actual_connected_component
    (f:X≃ₜY) (S:Set X) (x:X) (hx:x∈S) :
    f '' connectedComponentIn S x=connectedComponentIn (f '' S) (f x) := by
  refine Subset.antisymm (actual_end_image_component_subset f S x hx) ?_
  have Q : f.symm '' (f '' S)=S := by
    ext y
    constructor
    · rintro ⟨z,⟨w,W,rfl⟩,rfl⟩
      rwa [f.symm_apply_apply]
    · intro H
      exact ⟨f y,⟨y,H,rfl⟩,f.symm_apply_apply y⟩
  have H := actual_end_image_component_subset f.symm (f '' S) (f x) ⟨x,hx,rfl⟩
  rw [Q,f.symm_apply_apply] at H
  intro y Y
  exact ⟨f.symm y,H ⟨y,Y,rfl⟩,f.apply_symm_apply y⟩

def actualEndHomeoPullCompact (f:X≃ₜY) (K:{K:Set Y // IsCompact K}) : {K:Set X // IsCompact K} :=
  ⟨f ⁻¹' K.val,by
    rw [show f ⁻¹' K.val=f.symm '' K.val from actual_native_homeo_inverse_preimage_is_forward_image f.symm K.val]
    exact K.property.image f.symm.continuous⟩

def actualOriginalEndUnderNativeHomeo (f:X≃ₜY) (e:TopologicalEnd X) : TopologicalEnd Y where
  side K := f.symm ⁻¹' e.side (actualEndHomeoPullCompact f K)
  component K := by
    obtain ⟨x,X,H⟩:=e.component (actualEndHomeoPullCompact f K)
    refine ⟨f x,X,?_⟩
    rw [H,actual_native_homeo_inverse_preimage_is_forward_image]
    have Q:=actual_native_homeo_maps_actual_connected_component f
      ((actualEndHomeoPullCompact f K).valᶜ) x X
    have E : f '' (actualEndHomeoPullCompact f K).valᶜ=K.valᶜ := by
      ext y
      constructor
      · rintro ⟨z,Z,rfl⟩
        exact Z
      · intro Y
        exact ⟨f.symm y,fun U=>Y ((f.apply_symm_apply y) ▸ U),f.apply_symm_apply y⟩
    rwa [E] at Q
  compatible K L KL := fun _ H=>e.compatible (actualEndHomeoPullCompact f K)
    (actualEndHomeoPullCompact f L) (fun _ V=>KL V) H

private theorem actual_end_eq_of_all_sides {a b:TopologicalEnd X} (H:∀K,a.side K=b.side K) : a=b := by
  have E : a.side=b.side:=funext H
  cases a
  cases b
  cases E
  rfl

theorem actual_original_end_native_homeo_round_trip (f:X≃ₜY) (e:TopologicalEnd X) :
    actualOriginalEndUnderNativeHomeo f.symm (actualOriginalEndUnderNativeHomeo f e)=e := by
  apply actual_end_eq_of_all_sides
  intro K
  have E : actualEndHomeoPullCompact f (actualEndHomeoPullCompact f.symm K)=K := by
    apply Subtype.ext
    ext x
    change f.symm (f x)∈K.val↔x∈K.val
    rw [f.symm_apply_apply]
  change f ⁻¹' (f.symm ⁻¹' e.side (actualEndHomeoPullCompact f (actualEndHomeoPullCompact f.symm K)))=e.side K
  rw [E]
  ext x
  change f.symm (f x)∈e.side K↔x∈e.side K
  rw [f.symm_apply_apply]

def actualOriginalTopologicalEndsEquivOfNativeHomeo (f:X≃ₜY) : TopologicalEnd X≃TopologicalEnd Y where
  toFun := actualOriginalEndUnderNativeHomeo f
  invFun := actualOriginalEndUnderNativeHomeo f.symm
  left_inv := actual_original_end_native_homeo_round_trip f
  right_inv := actual_original_end_native_homeo_round_trip f.symm

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_native_homeo_maps_actual_connected_component
#print axioms EMClassification.ConverseGlue.actual_original_end_native_homeo_round_trip
#print axioms EMClassification.ConverseGlue.actualOriginalTopologicalEndsEquivOfNativeHomeo
