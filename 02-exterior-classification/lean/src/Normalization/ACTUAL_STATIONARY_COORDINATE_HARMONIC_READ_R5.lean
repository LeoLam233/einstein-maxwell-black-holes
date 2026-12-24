import TOD2_NORM_ACTUAL_HARMONIC_DENSITIZED_INVERSE_DERIVATIVE_R2
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_ORIENTATION_R5

/-! The three actual spatial rows of the densitized inverse in
the rest chart. The \`f\` factors cancel before differentiation
in both the spatial wave and the time-shift equation. -/
namespace EMClassification
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def normRestStationaryShear (θ:Fin 3→ℝ) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases (Fin.cases 1 θ) (fun i=>Fin.cases 0 (fun j=>(1:Matrix (Fin 3) (Fin 3) ℝ) i j))

def normRestStationaryDiagonal (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases (Fin.cases (-f) (fun _=>0)) (fun i=>Fin.cases 0 (fun j=>γ i j/f))

def normRestStationaryDiagonalInv (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases (Fin.cases (-f⁻¹) (fun _=>0)) (fun i=>Fin.cases 0 (fun j=>f*(γ⁻¹) i j))

def normRestStationaryCovariant (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) (θ:Fin 3→ℝ) :
    Matrix Ix4 Ix4 ℝ :=
  (normRestStationaryShear θ).transpose*normRestStationaryDiagonal f γ*normRestStationaryShear θ

private theorem norm_rest_shear_pair (θ η:Fin 3→ℝ) :
    normRestStationaryShear θ*normRestStationaryShear η=normRestStationaryShear (θ+η) := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,add_comm]
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

private theorem norm_rest_shear_zero :
    normRestStationaryShear (0:Fin 3→ℝ)=1 := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [normRestStationaryShear,Matrix.one_apply]
  all_goals
    intro h
    have H := congrArg Fin.val h
    simp at H

theorem norm_rest_actual_shear_det (θ:Fin 3→ℝ) :
    (normRestStationaryShear θ).det=1 := by
  let T := normRestStationaryShear θ
  change T.det=1
  have H (j:Fin 3) : T j.succ 0=0 := rfl
  have h0 : T 0 0=1 := rfl
  have E : T.submatrix Fin.succ Fin.succ=(1:Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [T,normRestStationaryShear,Matrix.submatrix_apply]
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [H,h0,E]

theorem norm_rest_actual_stationary_diagonal_inverse
    (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) (hf:f≠0) (hg:IsUnit γ.det) :
    normRestStationaryDiagonal f γ*normRestStationaryDiagonalInv f γ=1 := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryDiagonal,normRestStationaryDiagonalInv,Matrix.mul_apply,Fin.sum_univ_succ,hf]
    · simp [normRestStationaryDiagonal,normRestStationaryDiagonalInv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
      intro e
      have E := congrArg Fin.val e
      simp at E
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryDiagonal,normRestStationaryDiagonalInv,Matrix.mul_apply,Fin.sum_univ_succ]
    · have H (j:Fin 3) : (γ a j/f)*(f*(γ⁻¹) j b)=γ a j*(γ⁻¹) j b := by
        field_simp [hf]
      simp only [normRestStationaryDiagonal,normRestStationaryDiagonalInv,Matrix.mul_apply,
        Fin.sum_univ_succ,Fin.cases_succ,Fin.cases_zero,mul_zero,zero_add,H]
      change (γ*γ⁻¹) a b=(1:Matrix Ix4 Ix4 ℝ) a.succ b.succ
      rw [Matrix.mul_nonsing_inv γ hg]
      simp [Matrix.one_apply]

theorem norm_rest_actual_stationary_diag_det
    (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) :
    (normRestStationaryDiagonal f γ).det=-f*((f⁻¹)^(3:ℕ)*γ.det) := by
  let D := normRestStationaryDiagonal f γ
  change D.det=_
  have H (j:Fin 3) : D 0 j.succ=0 := rfl
  have h0 : D 0 0= -f := rfl
  have M : D.submatrix Fin.succ Fin.succ=f⁻¹ • γ := by
    ext i j
    simp [D,normRestStationaryDiagonal,Matrix.submatrix_apply,div_eq_mul_inv,mul_comm]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [H,h0,M]

end
end EMClassification
#print axioms EMClassification.norm_rest_actual_shear_det
#print axioms EMClassification.norm_rest_actual_stationary_diagonal_inverse
#print axioms EMClassification.norm_rest_actual_stationary_diag_det
