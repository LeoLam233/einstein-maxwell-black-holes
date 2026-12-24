import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Actual (T,Y,e₁,e₂) Lorentzian block from C30R L472–479.
The non-diagonal time/spatial inverse and the volume are the
physical ones, with N>0 and the prescribed orientation. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 4000000

def normTwistGram (f β : ℝ) : Tod4.FourMatrix :=
  !![-f,β,0,0;β,1,0,0;0,0,1,0;0,0,0,1]

def normTwistInverse (N f β : ℝ) : Tod4.FourMatrix :=
  !![-1/N^2,β/N^2,0,0;β/N^2,f/N^2,0,0;0,0,1,0;0,0,0,1]

theorem norm_twist_actual_frame_inverse (N f β : ℝ) (hp : 0<N) (eq : N^2=f+β^2) :
    (normTwistGram f β)⁻¹=normTwistInverse N f β := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normTwistGram,normTwistInverse,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  all_goals
    try rw [show f=N^2-β^2 by linarith only [eq]]
    field_simp [hp.ne']; ring

theorem norm_twist_actual_frame_determinant (f β : ℝ) :
    (normTwistGram f β).det=-(f+β^2) := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp only [normTwistGram] 
  norm_num [Matrix.det_fin_three,Fin.sum_univ_succ]
  have h : Fin.succAbove (1:Fin 4) (2:Fin 3)=(3:Fin 4) := by decide
  rw [h,show (![0,0,0,1]:Fin 4→ℝ) 3=1 from rfl]
  ring

theorem norm_twist_actual_frame_volume (N f β : ℝ) (hp : 0<N) (eq : N^2=f+β^2) :
    Real.sqrt (-(normTwistGram f β).det)=N := by
  rw [norm_twist_actual_frame_determinant,neg_neg,←eq,Real.sqrt_sq_eq_abs,abs_of_pos hp]

def normTwistTwoForm (a b₁ b₂ q c₁ c₂ : ℝ) : Tod4.FourMatrix :=
  !![0,a,b₁,b₂;-a,0,c₁,c₂;-b₁,-c₁,0,q;-b₂,-c₂,-q,0]

theorem norm_twist_actual_raised_three (N f β a b₁ b₂ q c₁ c₂ : ℝ)
    (hp : 0<N) (eq : N^2=f+β^2) :
    let G := normTwistGram f β
    let F := normTwistTwoForm a b₁ b₂ q c₁ c₂
    let W := (G⁻¹*F)*(G⁻¹).transpose
    W 2 3=q ∧ W 1 3=(β*b₂+f*c₂)/N^2 ∧ W 1 2=(β*b₁+f*c₁)/N^2 ∧
      W 3 2= -q ∧ W 3 1= -(β*b₂+f*c₂)/N^2 ∧ W 2 1= -(β*b₁+f*c₁)/N^2 := by
  dsimp only
  rw [norm_twist_actual_frame_inverse N f β hp eq]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  constructor
  · simp [normTwistInverse,normTwistTwoForm]
  constructor
  · simp [normTwistInverse,normTwistTwoForm]; ring
  constructor
  · simp [normTwistInverse,normTwistTwoForm]; ring
  constructor
  · simp [normTwistInverse,normTwistTwoForm]
  constructor
  · simp [normTwistInverse,normTwistTwoForm]; ring
  · simp [normTwistInverse,normTwistTwoForm]; ring

end
end EMClassification
#print axioms EMClassification.norm_twist_actual_frame_inverse
#print axioms EMClassification.norm_twist_actual_frame_volume
#print axioms EMClassification.norm_twist_actual_raised_three

