import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Write a true invertible linear map in the fixed native four
coefficient axes. The determinant receipt is paid by the matrix of the
actual inverse, not by an orientation or nondegeneracy assumption. -/
theorem other_end_actual_native_linear_equiv_column_matrix_is_invertible
    (C : (Ix4 → ℝ) ≃ₗ[ℝ] (Ix4 → ℝ)) :
    let J : FourMatrix := fun i j => C (Pi.single j 1) i
    IsUnit J.det := by
  intro J
  let K : FourMatrix := fun i j => C.symm (Pi.single j 1) i
  have expand (u : Ix4 → ℝ) : (∑ j : Ix4, u j • Pi.single j (1:ℝ)) = u := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have cRead (u : Ix4 → ℝ) (i : Ix4) : (J.mulVec u) i = C u i := by
    have h := congrArg (fun z => C z i) (expand u)
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    change (∑ j, J i j*u j) = _
    simpa only [J,mul_comm (u _)] using h
  have dRead (u : Ix4 → ℝ) (i : Ix4) : (K.mulVec u) i = C.symm u i := by
    have h := congrArg (fun z => C.symm z i) (expand u)
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    change (∑ j, K i j*u j) = _
    simpa only [K,mul_comm (u _)] using h
  have m (A : FourMatrix) (i j : Ix4) : (A.mulVec (Pi.single j 1)) i = A i j := by
    change (∑ k, A i k * (Pi.single j (1:ℝ) : Ix4 → ℝ) k) = A i j
    simp only [Pi.single_apply,mul_ite,mul_one,mul_zero]
    calc
      _ = (if j = j then A i j else 0) := Finset.sum_eq_single j
        (fun k _ hk => by simp [hk]) (fun hj => (hj (Finset.mem_univ j)).elim)
      _ = _ := by simp
  have hMul : J*K=1 := by
    ext i j
    rw [←m (J*K) i j,←m 1 i j,←Matrix.mulVec_mulVec,cRead]
    have hK : K.mulVec (Pi.single j (1:ℝ)) = C.symm (Pi.single j 1) := funext (dRead _)
    rw [hK,C.apply_symm_apply,Matrix.one_mulVec]
  have hDet := congrArg Matrix.det hMul
  rw [Matrix.det_mul,Matrix.det_one] at hDet
  exact isUnit_iff_ne_zero.mpr (fun h => by rw [h,zero_mul] at hDet; exact zero_ne_one hDet)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_native_linear_equiv_column_matrix_is_invertible