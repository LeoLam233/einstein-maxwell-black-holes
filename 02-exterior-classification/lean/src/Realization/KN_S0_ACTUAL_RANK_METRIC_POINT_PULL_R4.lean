import TOD2_REALIZATION_KN_ORIGINAL_ORIENTED_COFRAME_R4
import TOD2_REALIZATION_KN_S0_ACTUAL_PRODUCT_ELECTRIC_STRESS_R2
import integration_tod3.StationaryRankMetric
import integration_tod3.StationaryActualFlowboxRicci

/-! Finite true s=0 metric: diagonal radial/sphere product
pulled by the physical shear (τ,r,q,φ)↦(τ,r,q,φ−aτ).
Uses the actual rank adjustment w=dτ−Dη. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

def knSeedCorotatingJacobian (a:ℝ) : Mat :=
  !![1,0,0,0;0,1,0,0;0,0,1,0;-a,0,0,1]

def knSeedRankOnePrimitive (a s sig:ℝ) : V4 :=
  fun i=>stationTime i-sig⁻¹*knOrientedPhaseCoframe 0 a s 0 i

theorem kn_sZero_true_rank_one_phase_coframe
    (A a s sig:ℝ) (S:sig=A-a^2*s) (h:sig≠0) :
    knOrientedPhaseCoframe A a s*actualRankA stationTime (knSeedRankOnePrimitive a s sig) sig⁻¹=
      Matrix.diagonal ![sig,1,1,sig]*knSeedCorotatingJacobian a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualRankA,rankTerm_slot,stationTime,knSeedRankOnePrimitive,knOrientedPhaseCoframe,
      knSeedCorotatingJacobian,Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,Fin.sum_univ_four] <;>
    field_simp [h] <;> linarith only [S]

theorem kn_sZero_actual_rank_metric_is_true_product_pull
    (A a s d sig:ℝ) (S:sig=A-a^2*s) (h:sig≠0) :
    actualRankMetric (knSamePhysicalMetric A a s d sig) stationTime (knSeedRankOnePrimitive a s sig) sig⁻¹=
      (knSeedCorotatingJacobian a).transpose*actualKNSeedProductMetric d s*knSeedCorotatingJacobian a := by
  let N := knOrientedPhaseCoframe A a s
  let T := actualRankA stationTime (knSeedRankOnePrimitive a s sig) sig⁻¹
  let J := knSeedCorotatingJacobian a
  let C : Mat := Matrix.diagonal ![sig,1,1,sig]
  let B : Mat := Matrix.diagonal ![-(d/sig),sig/d,sig/s,s/sig]
  have e : N*T=C*J := kn_sZero_true_rank_one_phase_coframe A a s sig S h
  have R : sig⁻¹ • (C.transpose*B*C)=actualKNSeedProductMetric d s := by
    unfold C B
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    unfold actualKNSeedProductMetric
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [smul_eq_mul] <;>
      field_simp [h]
  change sig⁻¹ • (T.transpose*(N.transpose*B*N)*T)=_
  calc
    _=sig⁻¹ • ((N*T).transpose*B*(N*T)) := by rw [Matrix.transpose_mul]; congr 1; noncomm_ring
    _=sig⁻¹ • ((C*J).transpose*B*(C*J)) := by rw [e]
    _=J.transpose*(sig⁻¹ • (C.transpose*B*C))*J := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      noncomm_ring
    _=_ := by rw [R]

theorem kn_sZero_true_corotating_jacobian_det (a:ℝ) :
    (knSeedCorotatingJacobian a).det=1 := by
  unfold knSeedCorotatingJacobian
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_true_rank_one_phase_coframe
#print axioms EMClassification.KNConverse.kn_sZero_actual_rank_metric_is_true_product_pull
#print axioms EMClassification.KNConverse.kn_sZero_true_corotating_jacobian_det
