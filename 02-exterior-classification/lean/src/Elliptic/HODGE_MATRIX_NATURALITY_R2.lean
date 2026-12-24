import TOD4_RAISED_NABLA_MATRIX
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! Pointwise Hodge naturality for arbitrary invertible frames, not
restricted to coordinate changes. The two signed densities must be
related by the actual determinant, so reversal of orientation cannot
quietly change the Maxwell sign. -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

abbrev FourMatrix := Matrix Ix4 Ix4 ℝ

def leviPairMatrix (i j : Ix4) : FourMatrix :=
  fun a b => leviCivita i j a b

def signedHodgeMatrix (r : ℝ) (W : FourMatrix) : FourMatrix :=
  fun i j => (r/2) * ∑ a : Ix4, ∑ b : Ix4, leviCivita i j a b * W a b

def hodgeFirstPairPull (J : FourMatrix) (i j : Ix4) : FourMatrix :=
  ∑ k : Ix4, ∑ l : Ix4, (J k i * J l j) • leviPairMatrix k l

def matrixFrobeniusRead (U : FourMatrix) : FourMatrix →ₗ[ℝ] ℝ where
  toFun A := ∑ a : Ix4, ∑ b : Ix4, A a b * U a b
  map_add' A B := by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, ←mul_assoc, Finset.mul_sum, RingHom.id_apply]

theorem matrixFrobeniusRead_trace (A U : FourMatrix) :
    matrixFrobeniusRead U A = (A.transpose*U).trace := by
  change (∑ a : Ix4, ∑ b : Ix4, A a b * U a b) =
    ∑ a : Ix4, (A.transpose*U) a a
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem matrixFrobenius_read_pull (J A U : FourMatrix) :
    matrixFrobeniusRead U (J.transpose*A*J) =
    matrixFrobeniusRead (J*U*J.transpose) A := by
  rw [matrixFrobeniusRead_trace, matrixFrobeniusRead_trace,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = (J.transpose*(A.transpose*J*U)).trace := by congr 1; noncomm_ring
    _ = ((A.transpose*J*U)*J.transpose).trace := Matrix.trace_mul_comm _ _
    _ = _ := by congr 1; noncomm_ring

theorem hodgeMatrix_pull_firstPair_read
    (J W : FourMatrix) (i j : Ix4) (r : ℝ) :
    (J.transpose*signedHodgeMatrix r W*J) i j =
      (r/2) * matrixFrobeniusRead W (hodgeFirstPairPull J i j) := by
  have hR (k l : Ix4) : signedHodgeMatrix r W k l =
      (r/2)*matrixFrobeniusRead W (leviPairMatrix k l) := rfl
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,hodgeFirstPairPull,
    map_sum,map_smul,smul_eq_mul,hR,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Pointwise Hodge covariance with a signed actual volume. The
epsilon determinant receipt is precisely the all-four-slot pullback.
The raised tensors use the same J on the other two slots. -/
theorem hodgeNatural_with_actual_volume
    (J W W' : FourMatrix) (r r' : ℝ)
    (hVol : r' = r*J.det)
    (hRaised : J*W'*J.transpose = W)
    (hEps : ∀ i j : Ix4, J.transpose*(hodgeFirstPairPull J i j)*J =
      J.det • leviPairMatrix i j) :
    signedHodgeMatrix r' W' = J.transpose*signedHodgeMatrix r W*J := by
  ext i j
  calc
    _ = (r'/2)*matrixFrobeniusRead W' (leviPairMatrix i j) := rfl
    _ = (r/2)*matrixFrobeniusRead W' (J.det • leviPairMatrix i j) := by
      rw [hVol,map_smul,smul_eq_mul]
      ring
    _ = (r/2)*matrixFrobeniusRead W' (J.transpose*hodgeFirstPairPull J i j*J) := by rw [hEps i j]
    _ = (r/2)*matrixFrobeniusRead W (hodgeFirstPairPull J i j) := by
      rw [matrixFrobenius_read_pull,hRaised]
    _ = _ := (hodgeMatrix_pull_firstPair_read J W i j r).symm

theorem actualRaisedTensor_covariance
    (g g' F F' J : FourMatrix)
    (hg : IsUnit g.det) (hg' : IsUnit g'.det) (hJ : IsUnit J.det)
    (hMetric : g' = J.transpose*g*J)
    (hForm : F' = J.transpose*F*J) :
    J * ((g'⁻¹*F')*(g'⁻¹).transpose) * J.transpose =
      (g⁻¹*F)*(g⁻¹).transpose := by
  have hLeft : J*J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  have hgg : g'*g'⁻¹ = 1 := Matrix.mul_nonsing_inv g' hg'
  have hm : J*g'⁻¹*J.transpose = g⁻¹ := by
    have ht : (J⁻¹).transpose * J.transpose = 1 := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_one] using
        congrArg Matrix.transpose hLeft
    have hcompat : g*J = (J⁻¹).transpose*g' := by
      rw [hMetric]
      calc
        _ = ((J⁻¹).transpose * J.transpose)*g*J := by rw [ht,one_mul]
        _ = _ := by noncomm_ring
    have hc : g * (J*g'⁻¹*J.transpose) = 1 := by
      calc
        _ = (g*J) * g'⁻¹ * J.transpose := by noncomm_ring
        _ = ((J⁻¹).transpose*(g'*g'⁻¹))*J.transpose := by rw [hcompat]; noncomm_ring
        _ = 1 := by rw [hgg,mul_one,ht]
    have hk := congrArg (fun A : FourMatrix => g⁻¹*A) hc
    simpa only [←mul_assoc,Matrix.nonsing_inv_mul g hg,one_mul,mul_one] using hk
  rw [hForm, ←hm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  noncomm_ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.matrixFrobenius_read_pull
#print axioms EMClassification.Tod4.hodgeNatural_with_actual_volume
#print axioms EMClassification.Tod4.actualRaisedTensor_covariance
