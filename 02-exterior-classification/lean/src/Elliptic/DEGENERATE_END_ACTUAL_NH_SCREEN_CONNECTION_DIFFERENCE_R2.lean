import TOD4_DEGENERATE_END_ACTUAL_NH_ANGULAR_RANK_CHANGE_R3
import Mathlib.Tactic.Ring

/-! SO(2) curvature in a common oriented physical screen frame.
The connection difference is an ordinary one-form on overlaps;
the derivative of the rotating frame cancels before either
curvature is integrated. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped BigOperators
noncomputable section

abbrev ActualNHScreenRotationMatrix := Matrix (Fin 2) (Fin 2) ℝ

def actualNHScreenJ : ActualNHScreenRotationMatrix := !![0,-1;1,0]

theorem actualNH_same_screen_skew_endomorphism_is_one_rotation
    (A : ActualNHScreenRotationMatrix) (skew : ∀ i j,A i j= -A j i) :
    A=A 1 0 • actualNHScreenJ := by
  ext i j
  fin_cases i <;> fin_cases j
  · change A 0 0=A 1 0*0
    linarith only [skew 0 0]
  · change A 0 1=A 1 0*(-1)
    linarith only [skew 0 1]
  · change A 1 0=A 1 0*1
    exact (mul_one _).symm
  · change A 1 1=A 1 0*0
    linarith only [skew 1 1]

theorem actualNH_same_screen_orientation_transports_rotation
    (R : ActualNHScreenRotationMatrix) :
    R.transpose*actualNHScreenJ*R=R.det • actualNHScreenJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNHScreenJ,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two] <;> ring

theorem actualNH_same_screen_connection_matrices_commute
    (A B : ActualNHScreenRotationMatrix) (hA : ∀ i j,A i j= -A j i)
    (hB : ∀ i j,B i j= -B j i) :
    A*B=B*A := by
  rw [actualNH_same_screen_skew_endomorphism_is_one_rotation A hA,
    actualNH_same_screen_skew_endomorphism_is_one_rotation B hB]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm (A 1 0) (B 1 0)]

theorem actualNH_same_screen_connection_difference_cancels_common_frame_derivative
    (A B R S : ActualNHScreenRotationMatrix)
    (a b : ℝ) (Ar : A=a • actualNHScreenJ) (Br : B=b • actualNHScreenJ)
    (O : R.det=1) :
    (R.transpose*A*R+S)-(R.transpose*B*R+S)=(a-b) • actualNHScreenJ := by
  rw [Ar,Br,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    actualNH_same_screen_orientation_transports_rotation R,O,one_smul]
  rw [sub_smul]
  abel

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_screen_skew_endomorphism_is_one_rotation
#print axioms EMClassification.Tod4.actualNH_same_screen_orientation_transports_rotation
#print axioms EMClassification.Tod4.actualNH_same_screen_connection_matrices_commute
#print axioms EMClassification.Tod4.actualNH_same_screen_connection_difference_cancels_common_frame_derivative
