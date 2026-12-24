import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GAP_LIMIT_NONZERO_R3

namespace EMClassification
noncomputable section

/-- Opposition of normalized nonzero actual gap gradients
gives the positive scalar multiple needed by the axis readout. -/
theorem horizon_corner_normalized_opposition_scalar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : E) (_hp : P ≠ 0) (hq : Q ≠ 0)
    (h : ‖P‖⁻¹ • P = -(‖Q‖⁻¹ • Q)) :
    ∃ k > (0:ℝ), Q = -k • P := by
  have hqN := norm_pos_iff.mpr hq
  refine ⟨‖Q‖/‖P‖,div_pos hqN (norm_pos_iff.mpr _hp),?_⟩
  have hh := congrArg (fun v : E => ‖Q‖ • v) h
  rw [smul_neg,smul_smul,smul_smul,mul_inv_cancel₀ hqN.ne',one_smul] at hh
  rw [div_eq_mul_inv,neg_smul,hh,neg_neg]

end
end EMClassification
#print axioms EMClassification.horizon_corner_normalized_opposition_scalar
