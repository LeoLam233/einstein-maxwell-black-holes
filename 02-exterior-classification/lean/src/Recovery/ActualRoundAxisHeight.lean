import integration_tod3.RecoveryRoundHessian
import Mathlib.Tactic.FinCases

/-! Intrinsic angular read of the axial Killing field in C30R.
The formula for the recovered b holds over the entire *actual*
unit sphere, including the poles and the nonrotating case;
there is no division by sin θ or axial length. -/
namespace EMClassification.Tod3.Recovery
open PairedGeometry
open scoped BigOperators
noncomputable section

theorem actual_round_real_cross_triple (a b c : V3) :
    cross3 a (cross3 b c)=(dot3 a c) • b-(dot3 a b) • c := by
  funext i
  fin_cases i <;> simp [dot3,cross3,Pi.smul_apply,smul_eq_mul] <;> ring

theorem actual_round_tangent_cross_is_actual_normal
    (n v w : V3) (n1 : sq3 n=1) (nv : dot3 n v=0) (nw : dot3 n w=0) :
    cross3 v w=(dot3 n (cross3 v w)) • n := by
  have z : cross3 n (cross3 v w)=0 := by simp only [actual_round_real_cross_triple,nv,nw,zero_smul,sub_self]
  have N : dot3 n n=1 := n1
  have q := actual_round_real_cross_triple n n (cross3 v w)
  have e : cross3 n (0:V3)=0 := by
    funext i
    fin_cases i <;> simp [cross3]
  rw [z,e,N,one_smul] at q
  exact (sub_eq_zero.mp q.symm).symm

theorem actual_round_axial_double_form_is_normal_scalar
    (n a v w : V3) (n1 : sq3 n=1) (nv : dot3 n v=0) (nw : dot3 n w=0) :
    dot3 (cross3 a v) w-dot3 (cross3 a w) v =
      2*(dot3 a n)*dot3 n (cross3 v w) := by
  have e : dot3 (cross3 a v) w-dot3 (cross3 a w) v=2*dot3 a (cross3 v w) := by
    simp [dot3,cross3]
    ring
  have t := actual_round_tangent_cross_is_actual_normal n v w n1 nv nw
  have T : dot3 a (cross3 v w) = dot3 n (cross3 v w)*dot3 a n := by
    conv_lhs => rw [t]
    simp [dot3,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,T]
  ring

theorem actual_round_nonzero_tangent_area_for_each_unit_n
    (n : V3) (n1 : sq3 n=1) :
    ∃ v w : V3,dot3 n v=0 ∧ dot3 n w=0 ∧ 0<dot3 n (cross3 v w) := by
  classical
  let e : Fin 3→V3 := fun i j=>if i=j then 1 else 0
  have some : ∃ i : Fin 3,cross3 n (e i)≠0 := by
    by_contra! h
    have q0 := congrFun (h (0:Fin 3)) (2:Fin 3)
    have q1 := congrFun (h (0:Fin 3)) (1:Fin 3)
    have q2 := congrFun (h (1:Fin 3)) (2:Fin 3)
    have H0 : n 0=0 := by simpa [cross3,e] using q2
    have H1 : n 1=0 := by simpa [cross3,e] using q0
    have H2 : n 2=0 := by simpa [cross3,e] using q1
    unfold sq3 dot3 at n1
    rw [H0,H1,H2] at n1
    norm_num at n1
  obtain ⟨i,i0⟩ := some
  let v := cross3 n (e i)
  let w := cross3 n v
  have o (u : V3) : dot3 n (cross3 n u)=0 := by simp [dot3,cross3]; ring
  have p : 0<sq3 v := by
    by_contra! no
    have f0 : v 0=0 := by
      by_contra h
      nlinarith only [no,sq_pos_of_pos (abs_pos.mpr h),sq_nonneg (v 1),sq_nonneg (v 2),
        sq_abs (v 0),show sq3 v=(v 0)^2+(v 1)^2+(v 2)^2 by unfold sq3 dot3; ring]
    have f1 : v 1=0 := by
      by_contra h
      nlinarith only [no,sq_pos_of_pos (abs_pos.mpr h),sq_nonneg (v 0),sq_nonneg (v 2),
        sq_abs (v 1),show sq3 v=(v 0)^2+(v 1)^2+(v 2)^2 by unfold sq3 dot3; ring]
    have f2 : v 2=0 := by
      by_contra h
      nlinarith only [no,sq_pos_of_pos (abs_pos.mpr h),sq_nonneg (v 0),sq_nonneg (v 1),
        sq_abs (v 2),show sq3 v=(v 0)^2+(v 1)^2+(v 2)^2 by unfold sq3 dot3; ring]
    apply i0
    funext j
    fin_cases j
    · exact f0
    · exact f1
    · exact f2
  refine ⟨v,w,o (e i),o v,?_⟩
  have Vn : dot3 v n=dot3 n v := by unfold dot3; ring
  have T : cross3 v w=(sq3 v) • n := by
    unfold w
    rw [actual_round_real_cross_triple,Vn,o (e i),zero_smul,sub_zero]
    rfl
  rw [T]
  have e' : dot3 n ((sq3 v) • n)=(sq3 v)*sq3 n := by
    simp [dot3,sq3,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e',n1,mul_one]
  exact p

theorem actual_round_b_is_axis_height_and_C0_is_axis_sq
    (n a : V3) (b C₀ : ℝ) (n1 : sq3 n=1)
    (actualShiftCurl : ∀ v w,dot3 n v=0→dot3 n w=0→
      dot3 (cross3 a v) w-dot3 (cross3 a w) v=2*b*dot3 n (cross3 v w))
    (invariant : sq3 (cross3 a n)+b^2=C₀) :
    b=dot3 a n ∧ C₀=sq3 a := by
  obtain ⟨v,w,nv,nw,d⟩ := actual_round_nonzero_tangent_area_for_each_unit_n n n1
  have e := (actualShiftCurl v w nv nw).symm.trans
    (actual_round_axial_double_form_is_normal_scalar n a v w n1 nv nw)
  have eq : b=dot3 a n := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
    exact mul_right_cancel₀ d.ne' e
  refine ⟨eq,?_⟩
  rw [cross3_Lagrange,n1,mul_one,eq,sub_add_cancel] at invariant
  exact invariant.symm

#print axioms actual_round_tangent_cross_is_actual_normal
#print axioms actual_round_nonzero_tangent_area_for_each_unit_n
#print axioms actual_round_b_is_axis_height_and_C0_is_axis_sq
end
end EMClassification.Tod3.Recovery
