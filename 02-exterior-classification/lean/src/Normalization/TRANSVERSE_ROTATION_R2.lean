import TOD2_NORM_PLANAR_DIV_R3
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-! Actual rotation in the transverse two-frame. Conjugation
by the genuine Gram normalization preserves the negative
square, exactly the identity consumed by the cancellation. -/
namespace EMClassification
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 3000000

abbrev TransverseMatrix := Matrix (Fin 2) (Fin 2) ℝ

def normTransverseJ : TransverseMatrix := !![0,-1;1,0]

def normTransverseAct (M : TransverseMatrix) (v : NormPlane) : NormPlane :=
  normPlaneAct (M 0 0) (M 0 1) (M 1 0) (M 1 1) v

def normTransverseC (M : TransverseMatrix) (q : ℝ) : TransverseMatrix :=
  q • (M⁻¹ * normTransverseJ * M)

def normTransverseL (M : TransverseMatrix) (N : ℝ) (b : NormPlane) : NormPlane :=
  N⁻¹ • normTransverseAct (M⁻¹*normTransverseJ) b

theorem norm_transverse_act_mul (A B : TransverseMatrix) (v : NormPlane) :
    normTransverseAct (A*B) v=normTransverseAct A (normTransverseAct B v) := by
  unfold normTransverseAct normPlaneAct
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  apply Prod.ext <;> ring

theorem norm_transverse_act_add (M : TransverseMatrix) (v w : NormPlane) :
    normTransverseAct M (v+w)=normTransverseAct M v+normTransverseAct M w := by
  apply Prod.ext <;> simp [normTransverseAct,normPlaneAct] <;> ring

theorem norm_transverse_act_smul (M : TransverseMatrix) (a : ℝ) (v : NormPlane) :
    normTransverseAct M (a • v)=a • normTransverseAct M v := by
  apply Prod.ext <;> simp [normTransverseAct,normPlaneAct] <;> ring

theorem norm_transverse_smul_mat_act (M : TransverseMatrix) (a : ℝ) (v : NormPlane) :
    normTransverseAct (a • M) v=a • normTransverseAct M v := by
  apply Prod.ext <;> simp [normTransverseAct,normPlaneAct] <;> ring

theorem norm_transverse_act_id (v : NormPlane) : normTransverseAct 1 v=v := by
  unfold normTransverseAct normPlaneAct
  ext <;> simp

theorem norm_transverse_J_square : normTransverseJ*normTransverseJ=-(1:TransverseMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normTransverseJ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem norm_transverse_C_actual_square (M : TransverseMatrix) (h : IsUnit M.det) (q : ℝ) :
    normTransverseC M q * normTransverseC M q = (-(q^2)) • (1:TransverseMatrix) := by
  unfold normTransverseC
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have z : (M⁻¹*normTransverseJ*M)*(M⁻¹*normTransverseJ*M)=-(1:TransverseMatrix) := by
    calc
      _ = M⁻¹*(normTransverseJ*(M*M⁻¹)*normTransverseJ)*M := by noncomm_ring
      _ = M⁻¹*(normTransverseJ*normTransverseJ)*M := by rw [Matrix.mul_nonsing_inv _ h,mul_one]
      _ = _ := by rw [norm_transverse_J_square,mul_neg,mul_one,neg_mul,Matrix.nonsing_inv_mul _ h]
  rw [z,smul_neg,neg_smul,pow_two]

theorem norm_transverse_C_square_in_same_components (M : TransverseMatrix)
    (h : IsUnit M.det) (q : ℝ) (v : NormPlane) :
    normTransverseAct (normTransverseC M q) (normTransverseAct (normTransverseC M q) v)=
      (-(q^2)) • v := by
  rw [←norm_transverse_act_mul,norm_transverse_C_actual_square M h,
    norm_transverse_smul_mat_act,norm_transverse_act_id]

theorem norm_transverse_twist_from_same_physical_frame
    (M : TransverseMatrix) (hM : IsUnit M.det)
    (A Ω grad K : NormPlane) (D G N β f : ℝ) :
    normTransverseAct M (Ω-D • A)=N⁻¹ • normTransverseAct normTransverseJ
      (β • normTransverseAct M (grad-G • A)+f • K) →
    Ω = D • A+normTransverseAct (normTransverseC M (β/N)) (grad-G • A)+
      f • normTransverseL M N K := by
  intro h
  have T := congrArg (normTransverseAct M⁻¹) h
  rw [←norm_transverse_act_mul,Matrix.nonsing_inv_mul _ hM,norm_transverse_act_id,
    norm_transverse_act_smul,←norm_transverse_act_mul,norm_transverse_act_add,
    norm_transverse_act_smul,norm_transverse_act_smul,smul_add,smul_smul,smul_smul,
    ←norm_transverse_act_mul] at T
  unfold normTransverseC normTransverseL
  rw [norm_transverse_smul_mat_act,smul_smul]
  have s : β/N=N⁻¹*β := by rw [div_eq_mul_inv,mul_comm]
  rw [s,mul_comm f]
  rw [sub_eq_iff_eq_add] at T
  exact T.trans (by abel)

end
end EMClassification
#print axioms EMClassification.norm_transverse_C_actual_square
#print axioms EMClassification.norm_transverse_C_square_in_same_components
#print axioms EMClassification.norm_transverse_twist_from_same_physical_frame
