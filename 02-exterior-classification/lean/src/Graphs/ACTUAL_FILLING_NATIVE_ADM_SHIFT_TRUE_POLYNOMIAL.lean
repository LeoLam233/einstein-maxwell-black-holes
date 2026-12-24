import TOD4_MAXIMAL_FILLING_SHIFT_R2
import integration_tod3.StationaryRankMetricInverse

/-! The same filled ADM shift family is a time-column shear
of one static block. There is no inverse denominator depending
on s: the density is unchanged and every inverse entry is an
actual quadratic polynomial in the continuation parameter. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.StationaryTransform
open scoped Topology BigOperators
noncomputable section

def actualFillingADMTimeCovector : Ix4→ℝ := Fin.cases 1 (fun _=>0)

def actualFillingADMSpatialShift (Z : Ix3→ℝ) : Ix4→ℝ := Fin.cases 0 Z

def actualFillingADMShiftMatrix (g0 : Matrix Ix4 Ix4 ℝ) (Z : Ix3→ℝ) (s : ℝ) : Matrix Ix4 Ix4 ℝ :=
  actualRankMetric g0 (fun i=>s*actualFillingADMSpatialShift Z i) actualFillingADMTimeCovector 1

theorem actualFilling_shift_same_true_density_and_inverse_time_slot
    (g0 : Matrix Ix4 Ix4 ℝ) (Z : Ix3→ℝ) (s : ℝ) (U : IsUnit g0.det) :
    (actualFillingADMShiftMatrix g0 Z s).det=g0.det ∧
    (∀ i j,((actualFillingADMShiftMatrix g0 Z s)⁻¹) i j=
      g0⁻¹ i j-s*(actualFillingADMSpatialShift Z i*g0⁻¹ 0 j+
        actualFillingADMSpatialShift Z j*g0⁻¹ i 0)+
      s^2*actualFillingADMSpatialShift Z i*actualFillingADMSpatialShift Z j*g0⁻¹ 0 0) := by
  let T := fun i=>s*actualFillingADMSpatialShift Z i
  let a := actualFillingADMTimeCovector
  let B := actualRankB T a
  have H : (∑ i : Ix4,T i*a i)=1-(1:ℝ) := by
    simp only [Fin.sum_univ_succ,T,a,actualFillingADMSpatialShift,actualFillingADMTimeCovector,
      Fin.cases_zero,Fin.cases_succ,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,sub_self]
  have D : (actualFillingADMShiftMatrix g0 Z s).det=g0.det := by
    unfold actualFillingADMShiftMatrix
    rw [actual_rank_metric_det g0 T a 1 one_ne_zero H,one_pow,one_mul]
  refine ⟨D,?_⟩
  intro i j
  let Q := g0⁻¹
  let K := rankTerm T a
  have IR : (actualFillingADMShiftMatrix g0 Z s)⁻¹=B*Q*B.transpose := by
    unfold actualFillingADMShiftMatrix
    rw [actual_rank_metric_inverse_explicit g0 T a 1 one_ne_zero U H,inv_one,one_smul]
  have R (u : Ix4→ℝ) : (∑ k : Ix4,a k*u k)=u 0 := by
    simp only [Fin.sum_univ_succ,a,actualFillingADMTimeCovector,Fin.cases_zero,Fin.cases_succ,
      zero_mul,one_mul,Finset.sum_const_zero,add_zero]
  have KQ (i j : Ix4) : (K*Q) i j=T i*Q 0 j := by
    simp only [K,Matrix.mul_apply,rankTerm_slot,mul_assoc,←Finset.mul_sum]
    rw [R]
  have QK (i j : Ix4) : (Q*K.transpose) i j=T j*Q i 0 := by
    simp only [K,Matrix.mul_apply,Matrix.transpose_apply,rankTerm_slot]
    rw [show (∑ k : Ix4,Q i k*(T j*a k))=T j*(∑ k : Ix4,a k*Q i k) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by ring),R]
  have KQK (i j : Ix4) : ((K*Q)*K.transpose) i j=T i*T j*Q 0 0 := by
    rw [Matrix.mul_apply]
    simp only [KQ,Matrix.transpose_apply,K,rankTerm_slot]
    rw [show (∑ k : Ix4,(T i*Q 0 k)*(T j*a k))=(T i*T j)*(∑ k : Ix4,a k*Q 0 k) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by ring),R]
  rw [IR]
  change (((1:Matrix Ix4 Ix4 ℝ)-K)*Q*((1:Matrix Ix4 Ix4 ℝ)-K).transpose) i j=_
  rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,mul_sub,mul_one,sub_mul]
  simp only [Matrix.sub_apply,KQ,QK,KQK]
  change Q i j-T i*Q 0 j-(T j*Q i 0-T i*T j*Q 0 0)=_
  dsimp only [T]
  ring

theorem actualFilling_shift_same_time_covector_nonzero_pressure
    (g0 : Matrix Ix4 Ix4 ℝ) (Z : Ix3→ℝ) (s : ℝ) (U : IsUnit g0.det) (h : 0< -(g0⁻¹ 0 0)) :
    0< -((actualFillingADMShiftMatrix g0 Z s)⁻¹ 0 0) := by
  rw [(actualFilling_shift_same_true_density_and_inverse_time_slot g0 Z s U).2]
  simpa only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,mul_zero,add_zero,sub_zero] using h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_shift_same_true_density_and_inverse_time_slot
#print axioms EMClassification.Tod4.actualFilling_shift_same_time_covector_nonzero_pressure
