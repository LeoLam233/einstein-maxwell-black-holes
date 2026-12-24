import TOD6_OTHER_END_ACTUAL_NULL_DECOMP_IN_SWEPT_CUT_R2
import TOD6_OTHER_END_ACTUAL_SPACELIKE_NATIVE_FORM_NO_CORNER
open Function
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Equality of the two affine rays follows by testing only actual
sweep-tangent variations. The time direction need not lie inside
the swept spacelike tangent: its orthogonal normal is outside. -/
theorem other_end_actual_no_corner_from_tangent_variations_and_same_normal
    (D : E →L[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSym : ∀ x y, B x y = B y x) (hInj : Injective D)
    (hPos : ∀ w ≠ 0, 0 < B (D w) (D w))
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V)
    (n k l : V) (hN : B n n = -1) (hOrth : ∀ u, B n (D u) = 0)
    (hK : B k k = 0) (hL : B l l = 0) (hFk : B n k < 0) (hFl : B n l < 0)
    (hNo : ∀ w, B k (D w) < 0 → ¬ 0 < B l (D w)) :
    ∃ t : ℝ, 0 < t ∧ l = t • k := by
  obtain ⟨s,hs,a,hKa,ha,hKa'⟩ :=
    other_end_actual_null_tangent_normalized_spatial_part_of_same_cut
      D B hSym hInj hDim n k hN hOrth hK hFk
  obtain ⟨t,ht,b,hLb,hb,hLb'⟩ :=
    other_end_actual_null_tangent_normalized_spatial_part_of_same_cut
      D B hSym hInj hDim n l hN hOrth hL hFl
  let G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := {
    toFun := fun u => (B (D u)).comp D.toLinearMap
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro w
      simp [map_add,LinearMap.add_apply]
    map_smul' := by
      intro x y
      apply LinearMap.ext
      intro w
      simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  have hEq : a = b := by
    by_contra hn
    have hW := other_end_actual_spacelike_form_distinct_normalized_parts_shortens_both
      G (fun u v => hSym (D u) (D v)) hPos a b ha hb hn
    have hneg : B k (D (b-a)) < 0 := by
      rw [hKa']
      exact mul_neg_of_pos_of_neg hs hW.1
    have hpos : 0 < B l (D (b-a)) := by
      rw [hLb']
      exact mul_pos ht hW.2
    exact hNo _ hneg hpos
  refine ⟨t/s,div_pos ht hs,?_⟩
  rw [hKa,hLb,hEq,map_smul,map_smul,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hs.ne']

end
end EMClassification
#print axioms EMClassification.other_end_actual_no_corner_from_tangent_variations_and_same_normal