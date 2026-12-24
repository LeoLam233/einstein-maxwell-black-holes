import TOD2_CORNER_GNC_ACTUAL_ADAPTED_NULL_SCREEN_FRAME
import TOD4_LEVI_TABLE_R3

/-! Actual five Maxwell slots in the genuine, possibly non-orthonormal,
null screen: J and Y receive opposite cut-Hodge signs. -/
namespace EMClassification.WedgeEdge
open Tod4 Tod4.LeviTable
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncNullCutStar (p q s :ℝ) (U:Fin 2→ℝ) : Fin 2→ℝ :=
  (Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s) •
    ![q*U 0-p*U 1,s*U 0-q*U 1]

theorem gnc_written_null_Hodge_upper_is_skew (Q F:GMat)
    (A:∀i j:GIx,F j i= -F i j) (i j:GIx) :
    (Q*F*Q.transpose) j i= -(Q*F*Q.transpose) i j := by
  have S : F.transpose= -F := by
    ext u v
    exact A u v
  have R : (Q*F*Q.transpose).transpose = -(Q*F*Q.transpose) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul,Matrix.transpose_transpose,S,
      Matrix.neg_mul,Matrix.mul_neg,←mul_assoc]
  exact congrArg (fun G:GMat=>G i j) R

theorem gnc_written_null_Hodge_five_actual_slots (ρ:ℝ) (W:GMat)
    (A:∀i j:GIx,W j i= -W i j) :
    let H := signedHodgeMatrix ρ W
    H 1 2=ρ*W 0 3 ∧ H 1 3= -(ρ*W 0 2) ∧
      H 0 2= -(ρ*W 1 3) ∧ H 0 3=ρ*W 1 2 ∧ H 0 1=ρ*W 2 3 := by
  dsimp only
  unfold signedHodgeMatrix
  simp [Fin.sum_univ_four,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
    eps0123,eps0132,eps0213,eps0231,eps0312,eps0321,eps1203,eps1230,eps1302,eps1320,A 0 3,A 0 2,A 1 3,A 1 2,A 2 3]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 700000 in
theorem gnc_actual_written_null_physical_Hodge_reads_screen
    (p q s :ℝ) (D:0<gncScreenDet p q s) (F:GMat)
    (A:∀i j:GIx,F j i= -F i j) :
    let g := gncMetricMat 0 0 0 p q s
    let J := ![F 1 2,F 1 3]
    let Y := ![F 0 2,F 0 3]
    let H := physicalPointDual g F 1
    H 1 2= -(gncNullCutStar p q s J 0) ∧
    H 1 3= -(gncNullCutStar p q s J 1) ∧
    H 0 2=gncNullCutStar p q s Y 0 ∧
    H 0 3=gncNullCutStar p q s Y 1 ∧
    H 0 1=(Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s)*F 2 3 := by
  let g := gncMetricMat 0 0 0 p q s
  let Z := gncInvMat 0 0 0 p q s
  let d := gncScreenDet p q s
  let e := Real.sqrt d
  have I : g⁻¹=Z := gnc_true_matrix_inverse _ _ _ _ _ _ D.ne'
  have H : physicalPointDual g F 1=signedHodgeMatrix e (Z*F*Z.transpose) := by
    unfold physicalPointDual
    rw [I,show g.det= -d from gnc_actual_written_null_screen_metric_det 0 0 0 p q s,
      neg_neg,one_mul]
  have detZ := gnc_written_null_Hodge_five_actual_slots e (Z*F*Z.transpose)
    (fun i j=>gnc_written_null_Hodge_upper_is_skew Z F A i j)
  obtain ⟨h12,h13,h02,h03,h01⟩ := detZ
  change physicalPointDual g F 1 1 2=_ ∧ physicalPointDual g F 1 1 3=_ ∧
    physicalPointDual g F 1 0 2=_ ∧ physicalPointDual g F 1 0 3=_ ∧
    physicalPointDual g F 1 0 1=_
  have d22 : F 2 2=0 := by linarith only [A 2 2]
  have d33 : F 3 3=0 := by linarith only [A 3 3]
  rw [H,h12,h13,h02,h03,h01]
  simp [Z,gncNullCutStar,gncInvMat,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four,
    d22,d33,A 2 3]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp [D.ne'] <;> simp only [e,d,gncScreenDet] <;> ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_written_null_Hodge_upper_is_skew
#print axioms EMClassification.WedgeEdge.gnc_written_null_Hodge_five_actual_slots
#print axioms EMClassification.WedgeEdge.gnc_actual_written_null_physical_Hodge_reads_screen
