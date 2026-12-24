import integration_tod3.RecoveryActualRoundAxisHeight
import integration_tod3.RecoveryActualMPOrientedFluxTwo

/-! Whole-sphere axis selection in the actual Euclidean
orientation. A single SO(3) change of frame works also when
the axis vanishes and has the original sign-retaining angular
read; no chart or pole is dropped. -/
namespace EMClassification.Tod3.Recovery
open PairedGeometry SpinClifford
open scoped BigOperators
noncomputable section

theorem actual_round_sq_three_pos (u : V3) (u0 : u≠0) : 0<sq3 u := by
  have h : ∃ i : Fin 3,u i≠0 := by
    by_contra! q
    exact u0 (funext q)
  obtain ⟨i,hi⟩ := h
  unfold sq3 dot3
  fin_cases i
  · change u (0:Fin 3)≠0 at hi
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hi) (mul_self_nonneg _))
      (mul_self_nonneg _)
  · change u (1:Fin 3)≠0 at hi
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi))
      (mul_self_nonneg _)
  · change u (2:Fin 3)≠0 at hi
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_pos.mpr hi)

theorem actual_round_column_matrix_pair
    (a b c : V3) :
    (actualRecoveryThreeColumns a b c).transpose*actualRecoveryThreeColumns a b c =
      Matrix.of ![![dot3 a a,dot3 a b,dot3 a c],![dot3 b a,dot3 b b,dot3 b c],![dot3 c a,dot3 c b,dot3 c c]] := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> rfl

theorem actual_round_column_matrix_support_orientation
    (a b c : V3) :
    (actualRecoveryThreeColumns a b c).det=dot3 c (cross3 a b) := by
  rw [Matrix.det_fin_three]
  simp [actualRecoveryThreeColumns,dot3,cross3]
  ring

theorem actual_round_build_positive_angular_frame
    (n : V3) (n1 : sq3 n=1) :
    ∃ a b : V3,
      (actualRecoveryThreeColumns a b n).transpose*actualRecoveryThreeColumns a b n=1 ∧
      (actualRecoveryThreeColumns a b n).det=1 := by
  obtain ⟨v,w,nv,nw,Ar⟩ := actual_round_nonzero_tangent_area_for_each_unit_n n n1
  have v0 : v≠0 := by
    intro e
    rw [e] at Ar
    simp [cross3,dot3] at Ar
  let r := Real.sqrt (sq3 v)
  have rp : 0<r := Real.sqrt_pos.mpr (actual_round_sq_three_pos v v0)
  have rr : r^2=sq3 v := Real.sq_sqrt (actual_round_sq_three_pos v v0).le
  let a := r⁻¹ • v
  let b := cross3 n a
  have s (k : ℝ) (u z : V3) : dot3 (k • u) z=k*dot3 u z := by
    unfold dot3
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have comm (u z : V3) : dot3 u z=dot3 z u := by unfold dot3; ring
  have s' (k : ℝ) (u z : V3) : dot3 u (k • z)=k*dot3 u z := by
    rw [comm u (k • z),s,comm z u]
  have a1 : sq3 a=1 := by
    change dot3 (r⁻¹ • v) (r⁻¹ • v)=1
    rw [s,s',show dot3 v v=sq3 v from rfl,←rr]
    field_simp [rp.ne']
  have an : dot3 a n=0 := by unfold a; rw [s,comm v n,nv,mul_zero]
  have na : dot3 n a=0 := (comm n a).trans an
  have b1 : sq3 b=1 := by unfold b; rw [cross3_Lagrange,n1,a1,na,zero_pow (by decide : (2:ℕ)≠0),mul_one,sub_zero]
  have nb : dot3 n b=0 := by unfold b; simp [dot3,cross3]; ring
  have ab : dot3 a b=0 := by unfold b; simp [dot3,cross3]; ring
  have bn : dot3 b n=0 := (comm b n).trans nb
  have ba : dot3 b a=0 := (comm b a).trans ab
  have axial : cross3 a b=n := by
    unfold b
    have A : dot3 a a=1 := a1
    rw [actual_round_real_cross_triple,A,an,one_smul,zero_smul,sub_zero]
  refine ⟨a,b,?_ ,?_⟩
  · rw [actual_round_column_matrix_pair]
    have aA : dot3 a a=1 := a1
    have bB : dot3 b b=1 := b1
    have nN : dot3 n n=1 := n1
    rw [aA,bB,nN,an,na,nb,bn,ab,ba]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [actual_round_column_matrix_support_orientation,axial]
    exact n1

theorem actual_round_one_proper_axis_rotation
    (a : V3) :
    ∃ (ω : ℝ) (B : SpinRealMatrix),0≤ω ∧ ω^2=sq3 a ∧ B.transpose*B=1 ∧ B.det=1 ∧
      ∀ i,a i=ω*B i 2 := by
  by_cases z : a=0
  · refine ⟨0,1,le_rfl,?_ ,by simp,Matrix.det_one,?_⟩
    · rw [z]; simp [sq3,dot3]
    · intro i
      rw [z,zero_mul]
      rfl
  let ω := Real.sqrt (sq3 a)
  have wp : 0<ω := Real.sqrt_pos.mpr (actual_round_sq_three_pos a z)
  have wt : ω^2=sq3 a := Real.sq_sqrt (actual_round_sq_three_pos a z).le
  let n := ω⁻¹ • a
  have n1 : sq3 n=1 := by
    have W : sq3 n=(ω⁻¹)^2*sq3 a := by
      unfold n sq3 dot3
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [W,←wt]
    field_simp [wp.ne']
  obtain ⟨v,w,H,D⟩ := actual_round_build_positive_angular_frame n n1
  refine ⟨ω,actualRecoveryThreeColumns v w n,wp.le,wt,H,D,fun i=>?_⟩
  change a i=ω*(ω⁻¹*a i)
  rw [←mul_assoc,mul_inv_cancel₀ wp.ne',one_mul]

#print axioms actual_round_column_matrix_support_orientation
#print axioms actual_round_build_positive_angular_frame
#print axioms actual_round_one_proper_axis_rotation
end
end EMClassification.Tod3.Recovery
