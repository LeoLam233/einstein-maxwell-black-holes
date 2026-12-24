import TOD4_GRAPH_ACTUAL_ADAPTED_SYMBOL_INDUCED_INVERSE_R4
import TOD4_GRAPH_ACTUAL_FILLING_GLOBAL_VARIATIONAL_SLOTS_R6

/-! Exact quadratic energy under a genuine filling rechart.
The matrix here is the inverse of the metric on the original
maximal graph; the positive pressure factor is the same scalar
on the intersection of the actual charts. -/
namespace EMClassification.Tod4
open Set Function Matrix
open scoped BigOperators
noncomputable section

theorem actualFilling_inverse_induced_metric_overlap
    (h h' J : Matrix Ix3 Ix3 ℝ) (j : IsUnit J.det)
    (u : IsUnit h.det) (u' : IsUnit h'.det) (E : h'=J.transpose*h*J) :
    J*h'⁻¹*J.transpose=h⁻¹ := by
  let K := (J.transpose)⁻¹
  have Ju : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact j
  have l : K*J.transpose=1 := Matrix.nonsing_inv_mul _ Ju
  have D : J.transpose*(h*(J*h'⁻¹))=1 := by
    calc
      _ = h'*h'⁻¹ := by rw [E]; simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.mul_nonsing_inv _ u'
  have D' : h*(J*h'⁻¹)=K := by
    calc
      _ = (K*J.transpose)*(h*(J*h'⁻¹)) := by rw [l,Matrix.one_mul]
      _ = K := by rw [Matrix.mul_assoc,D,Matrix.mul_one]
  have b : h*(J*h'⁻¹*J.transpose)=1 := by rw [←Matrix.mul_assoc,D',l]
  calc
    _ = (h⁻¹*h)*(J*h'⁻¹*J.transpose) := by rw [Matrix.nonsing_inv_mul _ u,Matrix.one_mul]
    _ = h⁻¹ := by rw [Matrix.mul_assoc,b,Matrix.mul_one]

def actualFillingVariationCovectorColumn (v : Ix3→ℝ) : Matrix Ix3 (Fin 1) ℝ :=
  fun i _=>v i

def actualFillingWrittenInverseEnergy (A : Matrix Ix3 Ix3 ℝ) (p q : Ix3→ℝ) : ℝ :=
  ((actualFillingVariationCovectorColumn q).transpose*A*actualFillingVariationCovectorColumn p) 0 0

theorem actualFilling_written_inverse_energy_reads_slots
    (A : Matrix Ix3 Ix3 ℝ) (p q : Ix3→ℝ) :
    actualFillingWrittenInverseEnergy A p q=∑ i : Ix3,∑ j : Ix3,A i j*p j*q i := by
  simp only [actualFillingWrittenInverseEnergy,actualFillingVariationCovectorColumn,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualFilling_inverse_energy_preserves_same_shear_differentials
    (h h' J : Matrix Ix3 Ix3 ℝ) (j : IsUnit J.det)
    (u : IsUnit h.det) (u' : IsUnit h'.det) (E : h'=J.transpose*h*J)
    (a : ℝ) (p p' q q' : Ix3→ℝ)
    (Dp : p'=J.transpose.mulVec p) (Dq : q'=J.transpose.mulVec q) :
    a*actualFillingWrittenInverseEnergy h'⁻¹ p' q'=a*actualFillingWrittenInverseEnergy h⁻¹ p q := by
  let P := actualFillingVariationCovectorColumn p
  let Q := actualFillingVariationCovectorColumn q
  have pR : actualFillingVariationCovectorColumn p'=J.transpose*P := by
    ext i k
    change p' i=(J.transpose*P) i k
    rw [Dp]
    rfl
  have qR : actualFillingVariationCovectorColumn q'=J.transpose*Q := by
    ext i k
    change q' i=(J.transpose*Q) i k
    rw [Dq]
    rfl
  unfold actualFillingWrittenInverseEnergy
  rw [pR,qR,Matrix.transpose_mul,Matrix.transpose_transpose]
  change a*(Q.transpose*J*h'⁻¹*(J.transpose*P)) 0 0=a*(Q.transpose*h⁻¹*P) 0 0
  have I := actualFilling_inverse_induced_metric_overlap h h' J j u u' E
  rw [show Q.transpose*J*h'⁻¹*(J.transpose*P)=Q.transpose*(J*h'⁻¹*J.transpose)*P by
    simp only [Matrix.mul_assoc],I]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_inverse_induced_metric_overlap
#print axioms EMClassification.Tod4.actualFilling_written_inverse_energy_reads_slots
#print axioms EMClassification.Tod4.actualFilling_inverse_energy_preserves_same_shear_differentials
