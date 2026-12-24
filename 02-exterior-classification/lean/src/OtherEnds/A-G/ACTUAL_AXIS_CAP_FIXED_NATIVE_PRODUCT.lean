import TOD6_OTHER_END_ACTUAL_OPEN_AXIS_CAP_AVOIDS_PROPER_LINE
import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ SpaceModel = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Select a single admissible oblique projection after the actual
escape direction has been extracted. Its fixed kernel does not
contain that direction, and the linear chart remains contractive. -/
theorem other_end_actual_open_axis_cap_contains_same_native_projection_product
    (U : Set SpaceModel) (hU : IsOpen U) (hN : U.Nonempty)
    (d : SpaceModel) (hd : d ≠ 0) :
    ∃ e ∈ U, ∃ (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel),
      e ≠ 0 ∧ P d ≠ 0 ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, P v = 0 ↔ v ∈ ℝ ∙ e) ∧
      (∀ z, P (E z) = z.1) ∧ E (0,1) = e := by
  let K : Submodule ℝ SpaceModel := ℝ ∙ d
  have hK : K ≠ ⊤ := by
    intro h
    have hc : Module.finrank ℝ Kᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hd
    have hbot : Kᗮ = ⊥ := by rw [h]; simp
    rw [hbot,finrank_bot] at hc
    omega
  obtain ⟨x,hx⟩ := hN
  obtain ⟨e,heU,heK⟩ := other_end_actual_open_axis_cap_avoids_proper_submodule U hU hx K hK
  have he : e ≠ 0 := fun h => heK (h.symm ▸ K.zero_mem)
  obtain ⟨P,E,_,hP,hKer,hPE,hE⟩ := other_end_actual_fixed_projection_has_native_cartesian_product e he
  refine ⟨e,heU,P,E,he,?_,hP,hKer,hPE,hE⟩
  intro h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((hKer d).mp h)
  have hc₀ : c ≠ 0 := by
    intro h0
    apply hd
    simpa [h0] using hc.symm
  have h' : e = c⁻¹ • d := by rw [←hc,inv_smul_smul₀ hc₀]
  exact heK (h' ▸ K.smul_mem (c⁻¹) (Submodule.mem_span_singleton_self d))

end
end EMClassification
#print axioms EMClassification.other_end_actual_open_axis_cap_contains_same_native_projection_product

