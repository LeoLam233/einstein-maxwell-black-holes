import TOD6_OTHER_END_ACTUAL_STATIONARY_SWEEP_SPACELIKE_ALGEBRA
import NULL_AREA_RESTRICTED_LABEL_JET_R3
open Set
namespace EMClassification
noncomputable section

/-- If the three independent spacelike-sweep plane families miss the
far part of the actual component, its original Cartesian radial
coordinate is bounded. -/
theorem other_end_avoiding_three_independent_far_plane_families_is_bounded
    (A : Set SpaceModel) (L : SpaceModel ≃L[ℝ] SpaceModel)
    (R : ℝ)
    (hAvoid : ∀ i : Fin 3, ∀ c : ℝ, R < |c| → ∀ x ∈ A, L x i ≠ c) :
    ∃ C : ℝ, ∀ x ∈ A, ‖x‖ ≤ C := by
  refine ⟨‖L.symm.toContinuousLinearMap‖ * Real.sqrt (3 * R^2),fun x hx => ?_⟩
  have hB (i : Fin 3) : |L x i| ≤ R := by
    by_contra hn
    exact (hAvoid i (L x i) (lt_of_not_ge hn) x hx) rfl
  have hS : ‖L x‖^2 ≤ 3*R^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_le_sum (fun i _ => by
      simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (abs_nonneg (L x i)) (hB i) 2)).trans
      (by simp)
  have hN : ‖L x‖ ≤ Real.sqrt (3*R^2) := Real.le_sqrt_of_sq_le hS
  calc
    ‖x‖ = ‖L.symm.toContinuousLinearMap (L x)‖ := by rw [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply]
    _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ := L.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (norm_nonneg _)

end
end EMClassification
#print axioms EMClassification.other_end_avoiding_three_independent_far_plane_families_is_bounded

