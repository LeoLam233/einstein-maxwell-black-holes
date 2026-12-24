import TOD6_OTHER_END_ACTUAL_NATIVE_PAIRING_JET_PRICE_R4
open Set Filter
open scoped Topology BigOperators ContDiff
namespace EMClassification
noncomputable section

/-- Read a physical tangent estimate as an operator-norm estimate on the
actual projection section. Valid for each smooth branch at a corner,
where its derivative takes values in that branch's own tangent kernel. -/
theorem other_end_actual_section_pairing_operator_price
    {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Y → V) (F : V → ℝ) (p : Y) (D : V →L[ℝ] ℝ)
    (hA : DifferentiableAt ℝ A p) (hF : DifferentiableAt ℝ F (A p))
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hNorm : ‖fderiv ℝ A p‖ ≤ L)
    (hTan : ∀ v, D (fderiv ℝ A p v) = 0)
    (hPrice : ∀ v, D v = 0 → |fderiv ℝ F (A p) v| ≤ M * ‖v‖) :
    ‖fderiv ℝ (F ∘ A) p‖ ≤ M * L := by
  rw [(hF.hasFDerivAt.comp p hA.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM hL)
  intro v
  rw [ContinuousLinearMap.comp_apply,Real.norm_eq_abs]
  calc
    |fderiv ℝ F (A p) (fderiv ℝ A p v)| ≤ M * ‖fderiv ℝ A p v‖ := hPrice _ (hTan v)
    _ ≤ M * (‖fderiv ℝ A p‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ A p).le_opNorm v) hM
    _ ≤ M * (L * ‖v‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v)) hM
    _ = M * L * ‖v‖ := (mul_assoc _ _ _).symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_section_pairing_operator_price
