import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Carry a row of the tensor pulled to a genuine basis back to all
rows in the fixed original native frame. No uniform condition number
of the adapted basis is used in this exact identity. -/
theorem other_end_actual_pullback_row_relation_returns_native_contractions
    (G F J : FourMatrix) (hJ : IsUnit J.det) (i : Ix4) (c : ℝ)
    (h : ∀ j, (J.transpose*F*J) i j = c*((J.transpose*G*J) i j)) :
    ∀ j, ∑ k : Ix4, J k i*F k j = c*(∑ k : Ix4, J k i*G k j) := by
  let R := J⁻¹
  have hF : (J.transpose*F*J)*R = J.transpose*F := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv J hJ,Matrix.mul_one]
  have hG : (J.transpose*G*J)*R = J.transpose*G := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv J hJ,Matrix.mul_one]
  intro j
  change (J.transpose*F) i j = c*((J.transpose*G) i j)
  rw [←hF,←hG,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h,mul_assoc]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_pullback_row_relation_returns_native_contractions