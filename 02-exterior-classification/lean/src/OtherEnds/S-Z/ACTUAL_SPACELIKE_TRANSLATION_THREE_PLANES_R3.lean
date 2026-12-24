import TOD6_OTHER_END_ACTUAL_THREE_NEARBY_PLANE_NORMALS
import TOD2_NORM_ACTUAL_NORMALIZED_SHIFT_JETS_R6
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The normals for the same strictly spacelike translation can be
chosen to define one real Cartesian coframe. No lower bound for the
angle between the arbitrarily close chosen normals is required. -/
theorem other_end_spacelike_translation_produces_three_actual_plane_families
    (Y : SpaceModel) (N : ℝ) (hSp : |N| < ‖Y‖) :
    ∃ (v : Fin 3 → SpaceModel) (L : SpaceModel ≃L[ℝ] SpaceModel),
      (∀ i, |N| * ‖v i‖ < inner ℝ Y (v i)) ∧
      ∀ x i, L x i = inner ℝ (v i) x := by
  let U := {v : SpaceModel | |N| * ‖v‖ < inner ℝ Y v}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm) (innerSL ℝ Y).continuous
  have hY : Y ∈ U := by
    change |N| * ‖Y‖ < inner ℝ Y Y
    rw [real_inner_self_eq_norm_sq,pow_two]
    exact mul_lt_mul_of_pos_right hSp ((abs_nonneg N).trans_lt hSp)
  let w : SpaceModel := WithLp.toLp 2 (fun _ : Fin 3 => (1:ℝ))
  obtain ⟨ε,hε,hNon,hV⟩ := other_end_actual_three_nearby_plane_axes_in_any_open_cap U hU Y hY
    (innerSL ℝ Y w)
  let T := ε • ContinuousLinearMap.id ℝ SpaceModel + (innerSL ℝ Y).smulRight w
  have hI : Injective T := other_end_actual_nearby_normal_rows_are_independent _ ε hε.ne' w hNon
  have hOnto : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T.toLinearMap) rfl).mp hI
  let L := (LinearEquiv.ofBijective T.toLinearMap ⟨hI,hOnto⟩).toContinuousLinearEquiv
  refine ⟨fun i => Y + ε • endUnitAxis i,L,hV,fun x i => ?_⟩
  have hAx : inner ℝ (endUnitAxis i) x = x i := by
    rw [PiLp.inner_apply]
    have hu (j : Fin 3) : endUnitAxis i j = (if i = j then 1 else (0:ℝ)) := rfl
    simp [hu,mul_ite]
  rw [inner_add_left,real_inner_smul_left,hAx]
  change ε*x i + inner ℝ Y x * 1 = _
  ring

end
end EMClassification
#print axioms EMClassification.other_end_spacelike_translation_produces_three_actual_plane_families

