import TOD4_HORIZONTAL_SHARP_ACTUAL_CONGRUENCE_R3
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2
import integration_tod3.StationaryActualFlowboxRicci

namespace EMClassification.Tod4
open Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-- Every fixed-clock stationary chart overlap fixes both the unit
Killing column and the original time covector. This is an identity of
its genuine written four-column block, with no assumption on the
spatial axes beyond that exact block structure. -/
theorem c30rTod5_the_true_stationary_transition_preserves_both_actual_clock_slots
    (J : Matrix Ix3 Ix3 ℝ) :
    let P := actualFillingStationaryBlock J
    P *ᵥ stationTime=stationTime ∧ P.transpose *ᵥ stationTime=stationTime := by
  intro P
  have eval (G : Matrix Ix4 Ix4 ℝ) (i : Ix4) : (G *ᵥ stationTime) i=G i 0 := by
    change (∑ k : Ix4,G i k*stationTime k)=G i 0
    rw [Fin.sum_univ_succ]
    have a : stationTime 0=1 := by simp [stationTime]
    have b (k : Ix3) : stationTime k.succ=0 := by simp [stationTime]
    simp only [a,b,mul_one,mul_zero,Finset.sum_const_zero,add_zero]
  constructor
  · funext i
    rw [eval]
    cases i using Fin.cases <;> simp [P,actualFillingStationaryBlock,stationTime]
  · funext i
    rw [eval,Matrix.transpose_apply]
    cases i using Fin.cases <;> simp [P,actualFillingStationaryBlock,stationTime]

/-- The literal sharp rank perturbation of the same old physical
metric commutes with its actual fixed-clock coordinate transition.
In particular an unchanged-core room written in an additional
native chart still uses exactly the same positive Ernst factor,
the same invariant old Killing square and the same physical rank
parameter. The two old and sharp matrices are not two independently
registered tensor inputs. -/
theorem c30rTod5_the_original_sharp_rank_and_old_Killing_square_are_their_true_stationary_chart_congruences
    (G : Matrix Ix4 Ix4 ℝ) (J : Matrix Ix3 Ix3 ℝ) (l a : ℝ) :
    let P := actualFillingStationaryBlock J
    let G' := P.transpose*G*P
    sharpNorm G' stationTime=sharpNorm G stationTime ∧
      horizontalSharpMetric G' stationTime l a=P.transpose*horizontalSharpMetric G stationTime l a*P := by
  intro P G'
  have T : P *ᵥ stationTime=stationTime := (c30rTod5_the_true_stationary_transition_preserves_both_actual_clock_slots J).1
  have f : sharpNorm G' stationTime=sharpNorm G stationTime := by
    change -frameTwoEval (P.transpose*G*P) stationTime stationTime= -frameTwoEval G stationTime stationTime
    rw [frameTwoEval_pull,T]
  let ξ := G *ᵥ stationTime
  have h : G' *ᵥ stationTime=P.transpose *ᵥ ξ := by
    change (P.transpose*G*P) *ᵥ stationTime=P.transpose *ᵥ (G *ᵥ stationTime)
    simp only [←Matrix.mulVec_mulVec,T]
  have rank :
      rankTerm (P.transpose *ᵥ ξ) (P.transpose *ᵥ ξ)=P.transpose*rankTerm ξ ξ*P := by
    rw [matrix_mul_rankTerm,rankTerm_mul_matrix,←Matrix.mulVec_transpose]
  refine ⟨f,?_⟩
  change
    a • (G' - (sharpC l (sharpNorm G' stationTime)/(sharpQ l (sharpNorm G' stationTime))^2) •
      rankTerm (G' *ᵥ stationTime) (G' *ᵥ stationTime)) =
    P.transpose*(a • (G -
      (sharpC l (sharpNorm G stationTime)/(sharpQ l (sharpNorm G stationTime))^2) • rankTerm ξ ξ))*P
  rw [f,h,rank]
  dsimp only [G']
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_sharp_rank_and_old_Killing_square_are_their_true_stationary_chart_congruences
