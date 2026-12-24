import TOD2_NORM_TRANSVERSE_ACTUAL_GRAM_ROOT_R3
import TOD2_NORM_TWIST_SAME_PHYSICAL_ROWS_R5

/-! C30R L450–459: the two transverse vectors use the same
real b, not a separately chosen slice.  Their actual Gram
root orthonormalizes those exact vectors. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4270
set_option maxHeartbeats 2300000

def normTransverseActualHorizontal (b : (Fin 3)→ℝ) (i : Fin 2) (a : (Fin 3)) : ℝ :=
  (if a=i.castSucc then 1 else 0)-(b i.castSucc/b (2:(Fin 3)))*(if a=2 then 1 else 0)

def normTransverseActualSpatialGram (h : Matrix (Fin 3) (Fin 3) ℝ) (b : (Fin 3)→ℝ) :
    TransverseMatrix :=
  fun i j=>dotProduct (normTransverseActualHorizontal b i)
    (h *ᵥ normTransverseActualHorizontal b j)

def normTransverseActualOrthoBasis (b : (Fin 3)→ℝ) (M : TransverseMatrix) (i : Fin 2) (a : (Fin 3)) : ℝ :=
  ∑j:Fin 2,M i j*normTransverseActualHorizontal b j a

theorem norm_transverse_true_shift_annihilation
    (b : (Fin 3)→ℝ) (b0 : b (2:(Fin 3))≠0) (i : Fin 2) :
    dotProduct b (normTransverseActualHorizontal b i)=0 := by
  have key : i.castSucc≠(2:(Fin 3)) := by fin_cases i <;> decide
  unfold dotProduct normTransverseActualHorizontal
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  have aa (a : (Fin 3)) : a=i.castSucc↔i.castSucc=a := eq_comm
  have bb (a : (Fin 3)) : a=2↔(2:(Fin 3))=a := eq_comm
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  field_simp [b0]
  ring

theorem norm_transverse_true_Gram_orthonormalization
    (h : Matrix (Fin 3) (Fin 3) ℝ) (b : (Fin 3)→ℝ)
    (r s t : ℝ) (hr : 0<r) (ht : 0<t) (hD : 0<r*t-s^2)
    (actual : normTransverseActualSpatialGram h b=normTransverseGram r s t) :
    let M := normTransverseGramInverseRoot r s t
    let e := normTransverseActualOrthoBasis b M
    ∀i j:Fin 2,dotProduct (e i) (h *ᵥ e j)=(1:TransverseMatrix) i j := by
  intro M e i j
  let G := normTransverseActualSpatialGram h b
  have orth : M*G*Mᵀ=1 := by
    unfold G
    rw [actual]
    exact (norm_transverse_gram_root_actual_inverse r s t hr ht hD).2.2.2.2.1
  let S : Matrix (Fin 2) (Fin 3) ℝ := normTransverseActualHorizontal b
  have read (X : Matrix (Fin 2) (Fin 3) ℝ) (a b : Fin 2) :
      dotProduct (X a) (h *ᵥ X b)=(X*h*Xᵀ) a b := by
    simp only [dotProduct,Matrix.mulVec,Matrix.mul_apply,Matrix.transpose_apply]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro _ _
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have hS : G=S*h*Sᵀ := by
    ext a b
    exact read S a b
  change dotProduct ((M*S) i) (h *ᵥ (M*S) j)=_
  rw [read (M*S) i j]
  have H : (M*S)*h*(M*S)ᵀ=M*G*Mᵀ := by
    rw [hS,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [H,orth]

theorem norm_transverse_true_orthobasis_retains_shift_kernel
    (b : (Fin 3)→ℝ) (M : TransverseMatrix) (b0 : b (2:(Fin 3))≠0) (i : Fin 2) :
    dotProduct b (normTransverseActualOrthoBasis b M i)=0 := by
  unfold dotProduct normTransverseActualOrthoBasis
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [show ∀a, b a*(M i j*normTransverseActualHorizontal b j a)=
    M i j*(b a*normTransverseActualHorizontal b j a) by intro a;ring,←Finset.mul_sum,
    show (∑a:(Fin 3),b a*normTransverseActualHorizontal b j a)=0 from
      norm_transverse_true_shift_annihilation b b0 j]
  ring

end
end EMClassification
#print axioms EMClassification.norm_transverse_true_shift_annihilation
#print axioms EMClassification.norm_transverse_true_Gram_orthonormalization
#print axioms EMClassification.norm_transverse_true_orthobasis_retains_shift_kernel

