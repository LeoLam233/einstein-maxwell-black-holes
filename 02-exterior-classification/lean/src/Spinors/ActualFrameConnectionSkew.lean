import integration_tod3.SpinActualInfinitesimalRotationLift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual metric-connection law becomes skew after the very
same coframe change. No independent orthogonal connection is given. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def actualSpinFrameConnectionMatrix (P F Γ dP : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := (P*Γ-dP)*F

theorem actual_frame_connection_skew_from_metric
    (P F Γ dP h dh : Matrix (Fin 3) (Fin 3) ℝ)
    (met : P.transpose*P=h) (inv : P*F=1)
    (dhread : dP.transpose*P+P.transpose*dP=dh)
    (compat : Γ.transpose*h+h*Γ=dh) :
    (actualSpinFrameConnectionMatrix P F Γ dP).transpose+
      actualSpinFrameConnectionMatrix P F Γ dP=0 := by
  let M := P*Γ-dP
  have J : F.transpose*P.transpose=1 := by
    have q := congrArg Matrix.transpose inv
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using q
  have S : M.transpose*P+P.transpose*M=0 := by
    have E : M.transpose*P+P.transpose*M=
        (Γ.transpose*h+h*Γ)-(dP.transpose*P+P.transpose*dP) := by
      unfold M
      simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.sub_mul,Matrix.mul_sub]
      rw [Matrix.mul_assoc Γ.transpose P.transpose P,←Matrix.mul_assoc P.transpose P Γ,met]
      abel
    rw [E,dhread,compat,sub_self]
  change (M*F).transpose+M*F=0
  calc
    _ = F.transpose*(M.transpose*P+P.transpose*M)*F := by
      simp only [Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,inv,Matrix.mul_one]
      rw [←Matrix.mul_assoc F.transpose P.transpose (M*F),J,Matrix.one_mul]
    _ = 0 := by rw [S,Matrix.mul_zero,Matrix.zero_mul]

def actualSpinSkewCoefficients (A : Matrix (Fin 3) (Fin 3) ℝ) : Tangent :=
  ![A 1 0,A 2 0,A 2 1]

theorem actual_skew_coefficients_read_frame_contact (A : Matrix (Fin 3) (Fin 3) ℝ)
    (sk : A.transpose+A=0) (v : Tangent) :
    A.mulVec v=actualRotationAction (actualSpinSkewCoefficients A) v := by
  have sk0 (i j : Fin 3) : A i j= -A j i := by
    have H := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ=>B j i) sk
    change A i j+A j i=0 at H
    linarith only [H]
  have d (i : Fin 3) : A i i=0 := by linarith only [sk0 i i]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,actualRotationAction,actualSpinSkewCoefficients,Fin.sum_univ_succ,
      d,sk0 0 1,sk0 0 2,sk0 1 2] <;> ring

theorem actual_frame_connection_reads_derivative_frame
    (P F Γ dP dF : Matrix (Fin 3) (Fin 3) ℝ)
    (prod : dP*F+P*dF=0) :
    actualSpinFrameConnectionMatrix P F Γ dP=P*(dF+Γ*F) := by
  unfold actualSpinFrameConnectionMatrix
  simp only [Matrix.mul_add,Matrix.sub_mul,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc P Γ F]
  have E : P*dF= -(dP*F) := by
    calc
      _ = (dP*F+P*dF)-dP*F := by abel
      _ = _ := by rw [prod,zero_sub]
  rw [E]
  abel

#print axioms actual_frame_connection_skew_from_metric
#print axioms actual_skew_coefficients_read_frame_contact
#print axioms actual_frame_connection_reads_derivative_frame
end
end EMClassification.Tod3.SpinClifford
