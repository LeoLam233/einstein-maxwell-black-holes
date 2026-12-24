import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2

/-! The fixed physical reference density and the Lorentz density
carry the same actual stationary chart Jacobian. Thus the ratio
used by the global normalized divergence is one true scalar. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped BigOperators
noncomputable section

theorem actualFilling_stationary_pull_lorentz_density
    (J : Matrix Ix3 Ix3 ℝ) (g : Matrix Ix4 Ix4 ℝ) :
    let C := actualFillingStationaryBlock J
    Real.sqrt (-(C.transpose*g*C).det)=|J.det| * Real.sqrt (-g.det) := by
  intro C
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    show C.det=J.det from actualFilling_stationary_block_determinant J]
  rw [show -(J.det*g.det*J.det)=J.det^2*(-g.det) by ring,
    Real.sqrt_mul (sq_nonneg J.det),Real.sqrt_sq_eq_abs]

theorem actualFilling_stationary_pull_spatial_density
    (J h : Matrix Ix3 Ix3 ℝ) :
    Real.sqrt (J.transpose*h*J).det=|J.det| * Real.sqrt h.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  rw [show J.det*h.det*J.det=J.det^2*h.det by ring,
    Real.sqrt_mul (sq_nonneg J.det),Real.sqrt_sq_eq_abs]

theorem actualFilling_stationary_density_ratio_same_scalar
    (J : Matrix Ix3 Ix3 ℝ) (g : Matrix Ix4 Ix4 ℝ) (h : Matrix Ix3 Ix3 ℝ)
    (j : J.det≠0) :
    let C := actualFillingStationaryBlock J
    Real.sqrt (-(C.transpose*g*C).det)/Real.sqrt (J.transpose*h*J).det=
      Real.sqrt (-g.det)/Real.sqrt h.det := by
  intro C
  rw [actualFilling_stationary_pull_lorentz_density J g,actualFilling_stationary_pull_spatial_density]
  exact mul_div_mul_left _ _ (abs_pos.mpr j).ne'

theorem actualFilling_stationary_written_inverse_pull
    (J : Matrix Ix3 Ix3 ℝ) (g : Matrix Ix4 Ix4 ℝ)
    (j : IsUnit J.det) (gu : IsUnit g.det) :
    let C := actualFillingStationaryBlock J
    let K := actualFillingStationaryBlock J⁻¹
    (C.transpose*g*C)⁻¹=K*g⁻¹*K.transpose := by
  intro C K
  have CK : C*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=_
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ j,actualFilling_stationary_block_one]
  have KC : K*C=1 := by
    change actualFillingStationaryBlock J⁻¹*actualFillingStationaryBlock J=_
    rw [actualFilling_stationary_block_product,Matrix.nonsing_inv_mul _ j,actualFilling_stationary_block_one]
  apply Matrix.inv_eq_left_inv
  calc
    _ = K*g⁻¹*(K.transpose*C.transpose)*(g*C) := by simp only [Matrix.mul_assoc]
    _ = K*g⁻¹*(g*C) := by rw [←Matrix.transpose_mul,CK,Matrix.transpose_one,Matrix.mul_one]
    _ = K*(g⁻¹*g)*C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ gu,Matrix.mul_one,KC]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_stationary_pull_lorentz_density
#print axioms EMClassification.Tod4.actualFilling_stationary_pull_spatial_density
#print axioms EMClassification.Tod4.actualFilling_stationary_density_ratio_same_scalar
#print axioms EMClassification.Tod4.actualFilling_stationary_written_inverse_pull
