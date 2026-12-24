import integration_tod3.StationaryActualRankAngleFamily

/-! Adding a closed basic one-form to a primitive is a genuine
second rank-one gauge on the already transformed metric. Its
determinant is 1, and the reduction composes with the original
actual A, rather than changing the stationary generator. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

theorem actual_rank_compose_basic (T w v : V4) (D : ℝ)
    (D0 : D≠0) (hW : (∑ i,T i*w i)=1-D) :
    actualRankA T (w+v) D=actualRankA T w D*(1+rankTerm T v) := by
  let A := actualRankA T w D
  have hT := actual_rank_moves_same_Killing T w D D0 hW
  have hA : A*rankTerm T v=rankTerm T (fun j=>v j/D) := by
    ext i j
    have hTi : (∑ k,A i k*T k)=D⁻¹*T i := by
      simpa only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] using congrFun hT i
    simp only [Matrix.mul_apply,rankTerm_slot]
    calc
      _ = (∑ k,A i k*T k)*v j := by simp only [Finset.sum_mul,mul_assoc]
      _ = _ := by rw [hTi]; ring
  rw [mul_add,mul_one,show actualRankA T w D=A by rfl,hA]
  unfold A actualRankA
  ext i j
  simp only [Matrix.add_apply,rankTerm_slot,Pi.add_apply]
  ring

theorem actual_basicGauge_preserves_norm_slot (T w v : V4) (D : ℝ)
    (hW : (∑ i,T i*w i)=1-D) (hv : (∑ i,T i*v i)=0) :
    (∑ i,T i*(w+v) i)=1-D := by
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hW,hv,add_zero]

theorem actual_basicGauge_determinant_one (T v : V4)
    (hv : (∑ i,T i*v i)=0) :
    (1+rankTerm T v).det=1 := by
  have hA : actualRankA T v 1=1+rankTerm T v := by
    unfold actualRankA
    simp only [div_one]
  rw [←hA,actual_rank_det T v 1 one_ne_zero (by simpa only [sub_self] using hv),div_one]

theorem actual_added_primitive_metric_is_gauge
    (g : R4) (T w v : V4) (D : ℝ)
    (D0 : D≠0) (hW : (∑ i,T i*w i)=1-D) :
    actualRankMetric g T (w+v) D=
      (1+rankTerm T v).transpose*actualRankMetric g T w D*(1+rankTerm T v) := by
  unfold actualRankMetric
  rw [actual_rank_compose_basic T w v D D0 hW,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul]
  noncomm_ring

#print axioms actual_rank_compose_basic
#print axioms actual_basicGauge_preserves_norm_slot
#print axioms actual_basicGauge_determinant_one
#print axioms actual_added_primitive_metric_is_gauge
end
end EMClassification.Tod3.StationaryTransform

