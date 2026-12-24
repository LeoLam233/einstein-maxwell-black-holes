import integration_tod3.StationaryMetricAngle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing

/-! C30R L3147–3149. Differentiate the actual residual matrix
in the actual inverse rank-one pullback. This step uses products
of the same spacetime-slot matrices, not a scalar proxy ODE. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped BigOperators Topology
noncomputable section

def MatrixAngleDeriv (A : ℝ→R4) (dA : R4) (θ : ℝ) : Prop :=
  ∀ i j,HasDerivAt (fun t=>A t i j) (dA i j) θ

theorem actual_matrix_angle_mul (A B : ℝ→R4) (dA dB : R4) (θ : ℝ)
    (ha : MatrixAngleDeriv A dA θ) (hb : MatrixAngleDeriv B dB θ) :
    MatrixAngleDeriv (fun t=>A t*B t) (dA*B θ+A θ*dB) θ := by
  intro i j
  have H : HasDerivAt (fun t=>∑ k,A t i k*B t k j)
      (∑ k,(dA i k*B θ k j+A θ i k*dB k j)) θ :=
    HasDerivAt.fun_sum (fun k _=>(ha i k).mul (hb k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using H

theorem actual_matrix_angle_transpose (A : ℝ→R4) (dA : R4) (θ : ℝ)
    (ha : MatrixAngleDeriv A dA θ) :
    MatrixAngleDeriv (fun t=>(A t).transpose) dA.transpose θ :=
  fun i j=>ha j i

theorem actual_inverse_angle_from_actual_product
    (A B : ℝ→R4) (dA dB : R4) (θ : ℝ)
    (hA : MatrixAngleDeriv A dA θ) (hB : MatrixAngleDeriv B dB θ)
    (hleft : B θ*A θ=1) (hprod : ∀ᶠ t in 𝓝 θ,A t*B t=1) :
    dB= -(B θ*dA*B θ) := by
  have hz : dA*B θ+A θ*dB=0 := by
    ext i j
    have hd := (actual_matrix_angle_mul A B dA dB θ hA hB i j).deriv
    have hg : (fun t=>(A t*B t) i j) =ᶠ[𝓝 θ] (fun _=>(1:R4) i j) :=
      hprod.mono (fun _ ht=>congrArg (fun P : R4=>P i j) ht)
    rw [hg.deriv_eq,deriv_const] at hd
    exact hd.symm
  have h := congrArg (fun P : R4=>B θ*P) hz
  rw [mul_add,mul_zero,←mul_assoc (B θ) dA (B θ),←mul_assoc (B θ) (A θ) dB,
    hleft,one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

theorem actual_comoving_residual_derivative (B R : ℝ→R4) (M dB dR : R4) (θ : ℝ)
    (hB : MatrixAngleDeriv B dB θ) (hR : MatrixAngleDeriv R dR θ)
    (hBd : dB= -(M*B θ)) (hRd : dR=M.transpose*R θ+R θ*M) :
    MatrixAngleDeriv (fun t=>(B t).transpose*R t*B t) 0 θ := by
  have H := actual_matrix_angle_mul (fun t=>(B t).transpose*R t) B
    (dB.transpose*R θ+(B θ).transpose*dR) dB θ
      (actual_matrix_angle_mul (fun t=>(B t).transpose) R dB.transpose dR θ
        (actual_matrix_angle_transpose B dB θ hB) hR) hB
  have hz : (dB.transpose*R θ+(B θ).transpose*dR)*B θ+
        ((B θ).transpose*R θ)*dB=0 := by
    rw [hBd,hRd,Matrix.transpose_neg,Matrix.transpose_mul]
    noncomm_ring
  rw [hz] at H
  exact H

theorem actual_residual_zero_from_inverse_transport (A B R : R4)
    (hleft : B*A=1) (h : B.transpose*R*B=0) : R=0 := by
  -- Multiplication by A on both slots of the covariant residual.
  have ht : A.transpose*B.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hleft
  calc
    R = (A.transpose*B.transpose)*R*(B*A) := by rw [ht,hleft,one_mul,mul_one]
    _ = A.transpose*(B.transpose*R*B)*A := by noncomm_ring
    _ = 0 := by rw [h,mul_zero,zero_mul]

#print axioms actual_matrix_angle_mul
#print axioms actual_inverse_angle_from_actual_product
#print axioms actual_comoving_residual_derivative
#print axioms actual_residual_zero_from_inverse_transport
end
end EMClassification.Tod3.StationaryTransform

