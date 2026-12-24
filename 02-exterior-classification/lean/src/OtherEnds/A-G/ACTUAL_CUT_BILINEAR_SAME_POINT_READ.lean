import TOD6_OTHER_END_ACTUAL_WRITTEN_PAIRING_PRICE_FROM_JETS
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

def otherEndCutCoordBilinear (i j : Ix3) :
    SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ :=
  (show SpaceModel →L[ℝ] ℝ from EuclideanSpace.proj i).smulRight
    (show SpaceModel →L[ℝ] ℝ from EuclideanSpace.proj j)

def otherEndCutBilinearWritten (A : Matrix Ix3 Ix3 ℝ) :
    SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ :=
  ∑ i : Ix3, ∑ j : Ix3,
    A i j • (otherEndCutCoordBilinear i j)

theorem other_end_actual_cut_bilinear_written_reads_matrix
    (A : Matrix Ix3 Ix3 ℝ) (u v : SpaceModel) :
    otherEndCutBilinearWritten A u v = endMatrixPair A u v := by
  unfold otherEndCutBilinearWritten endMatrixPair
  simp [otherEndCutCoordBilinear,_root_.sum_apply,_root_.smul_apply,mul_assoc]

end
end EMClassification
#print axioms EMClassification.other_end_actual_cut_bilinear_written_reads_matrix