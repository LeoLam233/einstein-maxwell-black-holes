import TOD6_OTHER_END_ACTUAL_NATIVE_FRAME_SUM_READS_TWO_FORMS_R2
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

open Set Filter Function
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

private theorem matrix_congruence_as_two_column_contraction
    (P J : Tod4.FourMatrix) (i j : Ix4) :
    (J.transpose*P*J) i j = ∑ a : Ix4, ∑ b : Ix4, J a i*J b j*P a b := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- In any real matrix of original coefficient columns, the transformed
metric and Killing tensor are just evaluations on those same original
physical tangent vectors. This is the interface for the null/screen
matrix calculation. -/
theorem OriginalKIDEndContext.other_end_actual_native_congruence_reads_both_physical_forms
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel)
    (J : Tod4.FourMatrix) (i j : Ix4) :
    let p := Q.selectedEnd.ι x
    let U := Q.otherEndActualNativeFrameSum x (fun a => J a i)
    let V := Q.otherEndActualNativeFrameSum x (fun a => J a j)
    let F : ActualCovector M := fun y => Q.raw.g y (Q.raw.T y)
    (J.transpose*Q.actualOtherEndNativeFrameMetric x*J) i j = Q.raw.g p U V ∧
    (J.transpose*Q.actualOtherEndNativeKillingSkewMatrix x*J) i j = actualExteriorOne F p U V / 2 := by
  intro p U V F
  obtain ⟨hG,hF⟩ := Q.other_end_actual_native_matrix_reads_physically_summed_frames x (fun a => J a i) (fun a => J a j)
  constructor
  · exact (matrix_congruence_as_two_column_contraction _ _ _ _).trans hG.symm
  · exact (matrix_congruence_as_two_column_contraction _ _ _ _).trans hF.symm

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_congruence_reads_both_physical_forms