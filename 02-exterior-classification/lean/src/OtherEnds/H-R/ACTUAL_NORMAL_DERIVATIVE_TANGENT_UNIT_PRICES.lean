import TOD6_OTHER_END_ACTUAL_CARTESIAN_NORMAL_DERIVATIVE_PRICE_R2
open Set
namespace EMClassification
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bound the genuine Cartesian normal derivative directly from its
tangent row and the differentiated unit constraint. This formulation
requires no choice of a frame extending the physical normal. -/
theorem other_end_actual_normal_derivative_from_tangential_and_unit_prices
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (N D : V)
    (c C H M : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hFloor : ∀ v, c * ‖v‖^2 ≤ h v v) (hSym : ∀ u v, h u v = h v u)
    (hUnit : h N N = 1) (hN : ‖N‖ ≤ M)
    (hTan : ∀ v, h N v = 0 → |h D v| ≤ C * ‖v‖)
    (hNor : |h D N| ≤ H) :
    ‖D‖ ≤ (C/c) + H*M := by
  let Z := D - h D N • N
  have hD : D = Z + h D N • N := by simp [Z]
  have hz (hSym : h N D = h D N) : h N Z = 0 := by
    simp only [Z,map_sub,LinearMap.map_smul,smul_eq_mul,hUnit,mul_one,hSym,sub_self]
  have hZ0 : h N Z = 0 := hz (hSym N D)
  have hZ : h D Z = h Z Z := by
    conv_lhs => rw [hD]
    rw [map_add,LinearMap.add_apply,LinearMap.map_smul,LinearMap.smul_apply,smul_eq_mul,hZ0,mul_zero,add_zero]
  have hQ : c * ‖Z‖^2 ≤ C * ‖Z‖ := (hFloor Z).trans <|
    (le_abs_self _).trans (by simpa only [hZ] using hTan Z hZ0)
  have hV : ‖Z‖ ≤ C/c := by
    by_cases he : Z = 0
    · simpa [he] using (div_nonneg hC hc.le)
    · apply (le_div_iff₀ hc).mpr
      apply (le_of_mul_le_mul_right _ (norm_pos_iff.mpr he))
      calc
        ‖Z‖ * c * ‖Z‖ = c * ‖Z‖^2 := by ring
        _ ≤ _ := hQ
  rw [hD]
  exact (norm_add_le _ _).trans <| add_le_add hV (by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hNor hN (norm_nonneg _) hH)

end
end EMClassification
#print axioms EMClassification.other_end_actual_normal_derivative_from_tangential_and_unit_prices
