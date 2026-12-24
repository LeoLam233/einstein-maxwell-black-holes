import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- On the actual fixed-alpha rechart the time covector, not just its
negative sign, is unchanged. The result regards the full four-dimensional
matrix, so there is no loss from angular/radial off-diagonal entries. -/
theorem c30rTod5_the_same_four_dimensional_congruence_with_fixed_first_row_keeps_the_true_inverse_time_entry
    (B J:Matrix Ix4 Ix4 ℝ)(Bu:IsUnit B.det)(Ju:IsUnit J.det)
    (row:∀i,J 0 i=stationTime i):
    let C:=J.transpose*B*J
    IsUnit C.det ∧ (C⁻¹) 0 0=(B⁻¹) 0 0:=by
  intro C
  have Cu:IsUnit C.det:=by
    change IsUnit (J.transpose*B*J).det
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (Ju.mul Bu).mul Ju
  have h:J.transpose *ᵥ stationTime = stationTime:=by
    funext i
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,stationTime,
      Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,if_false,mul_zero,mul_one,
      Finset.sum_const_zero,add_zero] using row i
  have j:=c30rTod5_the_true_physical_scaled_chart_preserves_its_original_dual_clock_square
    B C J stationTime Bu Cu Ju rfl
  rw [h] at j
  have read (E:Matrix Ix4 Ix4 ℝ):
      c30rTod5ActualClockDualSquare E stationTime=(E⁻¹) 0 0:=by
    unfold c30rTod5ActualClockDualSquare frameTwoEval
    simp only [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,if_false,
      zero_mul,mul_zero,one_mul,mul_one,Finset.sum_const_zero,add_zero]
  rw [read,read] at j
  exact ⟨Cu,j.symm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_four_dimensional_congruence_with_fixed_first_row_keeps_the_true_inverse_time_entry
