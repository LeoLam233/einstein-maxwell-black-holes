import EINSTEIN_MAXWELL
import Mathlib.Tactic.NoncommRing

/-! Komar raising and metric compatibility, as exact matrix
identities. This is the real same-coordinate two-slot covariant
derivative and not a divergence of an independent Maxwell profile. -/
namespace EMClassification.Tod4
noncomputable section

/-- Differentiating q g = I and using metric compatibility fixes the
derivative of the same inverse metric. -/
theorem inverseMetricDerivative_from_compat
    (g q dg dq Γ : Matrix Ix4 Ix4 ℝ)
    (hqg : q * g = 1) (hgq : g * q = 1)
    (hprod : dq * g + q * dg = 0)
    (hdg : dg = Γ.transpose * g + g * Γ) :
    dq = -(Γ*q + q*Γ.transpose) := by
  have hd : dq * g = -(q*dg) := eq_neg_of_add_eq_zero_left hprod
  calc
    dq = (dq*g)*q := by rw [mul_assoc,hgq,mul_one]
    _ = -(q*(Γ.transpose*g+g*Γ))*q := by rw [hd,hdg]
    _ = -((q*Γ.transpose)*(g*q)+(q*g)*(Γ*q)) := by noncomm_ring
    _ = _ := by rw [hgq,hqg,mul_one,one_mul,add_comm]

/-- Both connection slots of the raised two-form are present, and
the two lower slots of the unraised form have the opposite sign. -/
theorem covariantDerivative_raise_two_matrix
    (q dq W dW Γ : Matrix Ix4 Ix4 ℝ)
    (hdq : dq = -(Γ*q+q*Γ.transpose)) :
    (dq*W*q.transpose + q*dW*q.transpose + q*W*dq.transpose) +
      Γ*(q*W*q.transpose) + (q*W*q.transpose)*Γ.transpose =
    q * (dW-Γ.transpose*W-W*Γ) * q.transpose := by
  rw [hdq,Matrix.transpose_neg,Matrix.transpose_add,
      Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  noncomm_ring

theorem raiseTwo_matrix_product (g W : Cov2) (x : SpaceTimeModel) :
    raiseTwo g W x = ((g x)⁻¹ * W x) * ((g x)⁻¹).transpose := by
  ext i j
  simp only [raiseTwo,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.inverseMetricDerivative_from_compat
#print axioms EMClassification.Tod4.covariantDerivative_raise_two_matrix
#print axioms EMClassification.Tod4.raiseTwo_matrix_product
