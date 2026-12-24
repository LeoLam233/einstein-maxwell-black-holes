import TOD4_SCHAUDER_ACTUAL_CHOLESKY_COORDINATES
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! The principal contraction after the true affine
normalization is the very same scalar equation. The leading
tensor is contravariant, the weak Hessian covariant, and their
densities have already been changed together. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphMatrixPair (A W : Matrix Ix3 Ix3 ℝ) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,A i j*W i j

theorem actualGraph_matrixPair_trace_read (A W : Matrix Ix3 Ix3 ℝ) :
    actualGraphMatrixPair A W=Matrix.trace (A.transpose*W) := by
  unfold actualGraphMatrixPair Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem actualGraph_same_affine_principal_Hessian_contraction
    (A W L K : Matrix Ix3 Ix3 ℝ) (h : L*K=1) (r : ℝ) :
    actualGraphMatrixPair (K*A*K.transpose) ((r^2) • (L.transpose*W*L))=
      r^2*actualGraphMatrixPair A W := by
  have V (B C : Matrix Ix3 Ix3 ℝ) :
      actualGraphMatrixPair B (r^2 • C)=r^2*actualGraphMatrixPair B C := by
    unfold actualGraphMatrixPair
    simp_rw [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [V,actualGraph_matrixPair_trace_read,actualGraph_matrixPair_trace_read,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  have h' : K.transpose*L.transpose=1 := by rw [←Matrix.transpose_mul,h,Matrix.transpose_one]
  have d : (K*(A.transpose*K.transpose))*(L.transpose*W*L)=K*(A.transpose*W)*L := by
    calc
      _ = K*A.transpose*(K.transpose*L.transpose)*W*L := by noncomm_ring
      _ = _ := by rw [h',Matrix.mul_one,Matrix.mul_assoc K A.transpose W]
  rw [d,Matrix.trace_mul_comm,←Matrix.mul_assoc,h,Matrix.one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_matrixPair_trace_read
#print axioms EMClassification.Tod4.actualGraph_same_affine_principal_Hessian_contraction
