import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2

/-! C30R L5480: the actual electric volume form dr∧dτ in the
registered product has exactly the two signed Ricci blocks. The
Maxwell stress uses the true matrix inverse, not a sign-free norm. -/
namespace EMClassification.KNConverse
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "M4" => (Matrix (Fin 4) (Fin 4) ℝ)

def actualKNSeedProductMetric (del s:ℝ) : M4 :=
  Matrix.diagonal ![-del,1/del,1/s,s]

def actualKNSeedProductInverse (del s:ℝ) : M4 :=
  Matrix.diagonal ![-(1/del),del,s,1/s]

def actualKNSeedElectricTwo : M4 :=
  !![0,-1,0,0; 1,0,0,0; 0,0,0,0; 0,0,0,0]

def actualKNSeedCurvature (del s:ℝ) : M4 :=
  Matrix.diagonal ![del,-(1/del),1/s,s]

theorem kn_sZero_actual_product_metric_inverse
    (del s:ℝ) (d:del≠0) (h:s≠0) :
    (actualKNSeedProductMetric del s)⁻¹=actualKNSeedProductInverse del s := by
  let G := actualKNSeedProductMetric del s
  let J := actualKNSeedProductInverse del s
  have u : G.det= -1 := by
    unfold G actualKNSeedProductMetric
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
    field_simp [d,h]
  have det : IsUnit G.det := isUnit_iff_ne_zero.mpr (u.trans_ne (by norm_num))
  have inv : G*J=1 := by
    unfold G J actualKNSeedProductMetric actualKNSeedProductInverse
    rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [d,h]
  calc
    G⁻¹=G⁻¹*1 := (mul_one _).symm
    _=G⁻¹*(G*J) := by rw [inv]
    _=(G⁻¹*G)*J := (mul_assoc _ _ _).symm
    _=J := by rw [Matrix.nonsing_inv_mul G det,one_mul]

theorem kn_sZero_actual_electric_product_stress_reads_two_Ricci_blocks
    (del s:ℝ) (d:del≠0) (h:s≠0) :
    (2:ℝ) • emStressPointMatrix (actualKNSeedProductMetric del s) actualKNSeedElectricTwo=
      actualKNSeedCurvature del s := by
  unfold emStressPointMatrix emStressRaisedScalar matrixFrobeniusRead
  rw [kn_sZero_actual_product_metric_inverse del s d h]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [actualKNSeedProductMetric,actualKNSeedProductInverse,actualKNSeedElectricTwo,actualKNSeedCurvature,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_four] <;>
    field_simp [d,h] <;> ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_product_metric_inverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_electric_product_stress_reads_two_Ricci_blocks
