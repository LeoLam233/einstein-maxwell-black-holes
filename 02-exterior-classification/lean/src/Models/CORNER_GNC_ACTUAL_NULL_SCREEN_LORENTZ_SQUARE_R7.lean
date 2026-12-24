import TOD2_CORNER_GNC_ACTUAL_ADAPTED_NULL_SCREEN_FRAME
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5

/-! The canonical GNC screen is actually Lorentz, not just a
formal choice of a matrix. Its positive screen Cholesky matrix
is used to read the real Hodge square. -/
namespace EMClassification.WedgeEdge
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncActualNullScreenLorentz (p q s:ℝ) : GMat :=
  !![1,-1/2,0,0; 1,1/2,0,0;
    0,0,Real.sqrt p,q/Real.sqrt p;0,0,0,Real.sqrt (gncScreenDet p q s/p)]

set_option maxHeartbeats 800000 in
theorem gnc_actual_null_screen_Lorentz_read (p q s:ℝ) (P:0<p) (D:0<gncScreenDet p q s) :
    let J := gncActualNullScreenLorentz p q s
    IsUnit J.det ∧ gncMetricMat 0 0 0 p q s=J.transpose*ηLorentzFour*J := by
  let J := gncActualNullScreenLorentz p q s
  let u := Real.sqrt p
  let v := Real.sqrt (gncScreenDet p q s/p)
  have u0 : 0<u := Real.sqrt_pos.2 P
  have v0 : 0<v := Real.sqrt_pos.2 (div_pos D P)
  have U : u^2=p := Real.sq_sqrt P.le
  have V : v^2=gncScreenDet p q s/p := Real.sq_sqrt (div_nonneg D.le P.le)
  have j : J.det=u*v := by
    unfold J
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    norm_num [gncActualNullScreenLorentz,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
    ring
  refine ⟨isUnit_iff_ne_zero.mpr (by rw [j]; exact (mul_pos u0 v0).ne'),?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [gncActualNullScreenLorentz,gncMetricMat,ηLorentzFour,Tod3.Recovery.mpChartDiagonal,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]
  · nlinarith only [U]
  · change q=u*(q/u)
    field_simp [u0.ne']
  · change q=(q/u)*u
    field_simp [u0.ne']
  · change s=(q/u)*(q/u)+v*v
    rw [←sq,div_pow,U,←sq,V]
    unfold gncScreenDet
    field_simp [P.ne']
    ring
 
theorem gnc_actual_null_screen_double_Hodge (p q s:ℝ) (P:0<p)
    (D:0<gncScreenDet p q s) (F:GMat) (A:∀i j:GIx,F i j= -F j i) :
    let g := gncMetricMat 0 0 0 p q s
    physicalPointDual g (physicalPointDual g F 1) 1= -F := by
  let g := gncMetricMat 0 0 0 p q s
  let J := gncActualNullScreenLorentz p q s
  obtain ⟨U,R⟩ := gnc_actual_null_screen_Lorentz_read p q s P D
  exact physicalPointDual_square_in_real_frame g F J 1 (Or.inl rfl) U R A

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_null_screen_Lorentz_read
#print axioms EMClassification.WedgeEdge.gnc_actual_null_screen_double_Hodge
