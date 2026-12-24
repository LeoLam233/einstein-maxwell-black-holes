import TOD6_OTHER_END_ACTUAL_THREE_FAR_PLANE_FAMILIES_BOUND_R2
open Set
namespace EMClassification
noncomputable section

/-- The scalar plane cutoff may differ by axis, but all three bound
one and the same original Cartesian radius. -/
theorem other_end_actual_three_coordinate_bounds_close_radial_cutoff
    (A : Set SpaceModel) (L : SpaceModel ≃L[ℝ] SpaceModel)
    (hB : ∀ i : Fin 3, ∃ C : ℝ, ∀ x ∈ A, |L x i| ≤ C) :
    ∃ C : ℝ, ∀ x ∈ A, ‖x‖ ≤ C := by
  classical
  choose C hC using hB
  apply other_end_avoiding_three_independent_far_plane_families_is_bounded A L
    (∑ i : Fin 3, |C i|)
  intro i c hc x hx he
  have hi : C i ≤ ∑ j : Fin 3, |C j| := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))
  exact (not_lt_of_ge ((hC i x hx).trans hi)) (he.symm ▸ hc)

end
end EMClassification
#print axioms EMClassification.other_end_actual_three_coordinate_bounds_close_radial_cutoff
