import TOD4_GRAPH_MEAN_CURVATURE_R8

/-! Exact pointwise transport of the full pressure and
raised conormal under one genuine stationary chart linear
map. Positive density factors are separated from this
tensor equality, so the normal is not rescaled twice. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped BigOperators
noncomputable section

theorem actualFilling_dot_pair_transpose_vector
    (J : Matrix Ix4 Ix4 ℝ) (a b : Ix4→ℝ) :
    (J.transpose.mulVec a) ⬝ᵥ b=a ⬝ᵥ (J.mulVec b) := by
  change (∑ i : Ix4,(∑ j : Ix4,J j i*a j)*b i)=∑ j : Ix4,a j*(∑ i : Ix4,J j i*b i)
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualFilling_stationary_norm_pressure_transport
    (J K Q : Matrix Ix4 Ix4 ℝ) (a : Ix4→ℝ) (jk : J*K=1) :
    let Q' := K*Q*K.transpose
    let a' := J.transpose.mulVec a
    Q'.mulVec a'=K.mulVec (Q.mulVec a) ∧
      (-(a' ⬝ᵥ Q'.mulVec a'))= -(a ⬝ᵥ Q.mulVec a) := by
  intro Q' a'
  have M : Q'*J.transpose=K*Q := by
    change (K*Q*K.transpose)*J.transpose=K*Q
    rw [Matrix.mul_assoc (K*Q),←Matrix.transpose_mul,jk,Matrix.transpose_one,Matrix.mul_one]
  have H : Q'.mulVec a'=K.mulVec (Q.mulVec a) := by
    change Q'.mulVec (J.transpose.mulVec a)=K.mulVec (Q.mulVec a)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,M]
  refine ⟨H,?_⟩
  rw [H]
  change -((J.transpose.mulVec a) ⬝ᵥ (K.mulVec (Q.mulVec a)))=_
  rw [actualFilling_dot_pair_transpose_vector,Matrix.mulVec_mulVec,jk,Matrix.one_mulVec]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_dot_pair_transpose_vector
#print axioms EMClassification.Tod4.actualFilling_stationary_norm_pressure_transport