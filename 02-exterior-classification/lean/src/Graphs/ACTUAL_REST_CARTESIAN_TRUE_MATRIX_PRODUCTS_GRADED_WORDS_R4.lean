import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4

open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- Slotwise real regularity and prices on an unchanged physical
matrix. Matrix multiplication is a finite true contraction. -/
def actualOuterSameWrittenMatrixSmooth (P : SpaceModel→Matrix Ix4 Ix4 ℝ) (R : ℝ) : Prop :=
  ∀ i j,ContDiffOn ℝ ∞ (fun x=>P x i j) (restActualExteriorOpen R)

def actualOuterSameWrittenMatrixPureRate (P : SpaceModel→Matrix Ix4 Ix4 ℝ) (k : ℕ) : Prop :=
  ∀ i j,actualOuterAllCartesianWeightedRates (fun x=>P x i j) k actualOuterPureWeight

theorem actualOuter_same_written_true_matrix_mul_smooth_and_pure
    (A B : SpaceModel→Matrix Ix4 Ix4 ℝ) (R : ℝ) (j k : ℕ)
    (AS : actualOuterSameWrittenMatrixSmooth A R) (BS : actualOuterSameWrittenMatrixSmooth B R)
    (AR : actualOuterSameWrittenMatrixPureRate A j) (BR : actualOuterSameWrittenMatrixPureRate B k) :
    actualOuterSameWrittenMatrixSmooth (fun x=>A x*B x) R ∧
    actualOuterSameWrittenMatrixPureRate (fun x=>A x*B x) (j+k) := by
  constructor <;> intro i l
  · simp only [Matrix.mul_apply]
    exact ContDiffOn.sum (fun r _=>(AS i r).mul (BS r l))
  · simp only [Matrix.mul_apply]
    exact actualOuter_same_weighted_word_rate_finite_sum_on_end R Finset.univ
      (fun r x=>A x i r*B x r l) (j+k) _ (fun r _=>(AS i r).mul (BS r l))
      (fun r _=>actualOuter_same_pure_word_rates_multiply R _ _ j k (AS i r) (BS r l) (AR i r) (BR r l))

theorem actualOuter_same_written_true_matrix_transpose_preserves_pure_rates
    (A : SpaceModel→Matrix Ix4 Ix4 ℝ) (R : ℝ) (n : ℕ)
    (AS : actualOuterSameWrittenMatrixSmooth A R) (AR : actualOuterSameWrittenMatrixPureRate A n) :
    actualOuterSameWrittenMatrixSmooth (fun x=>(A x).transpose) R ∧
    actualOuterSameWrittenMatrixPureRate (fun x=>(A x).transpose) n :=
  ⟨fun i j=>AS j i,fun i j=>AR j i⟩

theorem actualOuter_same_written_true_matrix_constant_pure
    (A : Matrix Ix4 Ix4 ℝ) (R : ℝ) :
    actualOuterSameWrittenMatrixSmooth (fun _=>A) R ∧ actualOuterSameWrittenMatrixPureRate (fun _=>A) 0 :=
  ⟨fun _ _=>contDiffOn_const,fun i j=>actualOuter_same_constant_has_pure_order_zero (A i j)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_written_true_matrix_mul_smooth_and_pure
#print axioms EMClassification.Tod4.actualOuter_same_written_true_matrix_transpose_preserves_pure_rates
#print axioms EMClassification.Tod4.actualOuter_same_written_true_matrix_constant_pure

