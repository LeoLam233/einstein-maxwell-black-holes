import TOD2_CORNER_GNC_ACTUAL_INVERSE_AND_CHRISTOFFEL_R3
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

/-! The actual C30R null-screen basis shift. This is a change of
columns in exactly the stated Gaussian null metric, of determinant
one, without choosing a second metric or a diagonal screen. -/
namespace EMClassification.WedgeEdge
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncWrittenNullScreenShift (a b c p q s:ℝ) : GMat :=
  let d := gncScreenDet p q s
  let H₂ := (q*c-s*b)/d
  let H₃ := (q*b-p*c)/d
  let G := -a-b*H₂-c*H₃
  !![1,0,0,0; G/2,1,0,0; H₂,0,1,0; H₃,0,0,1]

theorem gnc_actual_written_null_screen_shift_det (a b c p q s:ℝ) :
    (gncWrittenNullScreenShift a b c p q s).det=1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [gncWrittenNullScreenShift,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]

set_option maxHeartbeats 700000 in
theorem gnc_actual_written_null_screen_shift_gram
    (a b c p q s:ℝ) (D:gncScreenDet p q s≠0) :
    let J := gncWrittenNullScreenShift a b c p q s
    J.transpose*gncMetricMat a b c p q s*J=gncMetricMat 0 0 0 p q s := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gncWrittenNullScreenShift,gncMetricMat,Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp [D] <;> unfold gncScreenDet <;> ring

theorem gnc_actual_written_null_screen_metric_det (a b c p q s:ℝ) :
    (gncMetricMat a b c p q s).det= -(gncScreenDet p q s) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [gncMetricMat,gncScreenDet,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  ring

theorem gnc_actual_written_null_screen_shift_preserves_physical_dual
    (a b c p q s:ℝ) (D:0<gncScreenDet p q s) (F:GMat) :
    let J := gncWrittenNullScreenShift a b c p q s
    physicalPointDual (gncMetricMat 0 0 0 p q s) (J.transpose*F*J) 1 =
      J.transpose*physicalPointDual (gncMetricMat a b c p q s) F 1*J := by
  let J := gncWrittenNullScreenShift a b c p q s
  have old : (gncMetricMat a b c p q s).det<0 := by
    rw [gnc_actual_written_null_screen_metric_det]
    exact neg_neg_of_pos D
  have new : (gncMetricMat 0 0 0 p q s).det<0 := by
    rw [gnc_actual_written_null_screen_metric_det]
    exact neg_neg_of_pos D
  exact physicalPointDual_covariant _ _ _ _ J 1 1 (Or.inl rfl) (Or.inl rfl)
    old new (gnc_actual_written_null_screen_shift_gram _ _ _ _ _ _ D.ne').symm rfl
    (by rw [gnc_actual_written_null_screen_shift_det];norm_num)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_written_null_screen_shift_det
#print axioms EMClassification.WedgeEdge.gnc_actual_written_null_screen_shift_gram
#print axioms EMClassification.WedgeEdge.gnc_actual_written_null_screen_metric_det
#print axioms EMClassification.WedgeEdge.gnc_actual_written_null_screen_shift_preserves_physical_dual
