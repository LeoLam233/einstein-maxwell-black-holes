import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The two distinct true null normals span a Lorentzian
plane; their common tangent screen is positive definite.
The proof uses their unit spatial directions and preserves
both normalization factors. -/
namespace EMClassification
open scoped RealInnerProductSpace
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normWedgeSplitLorentzPair (x y:ℝ×E) : ℝ :=
  -x.1*y.1+inner ℝ x.2 y.2

theorem norm_wedge_distinct_future_null_and_common_screen
    (u v:ℝ×E) (u0:0<u.1) (v0:0<v.1)
    (nu:‖u.2‖=u.1) (nv:‖v.2‖=v.1)
    (sep:u.1⁻¹ • u.2≠v.1⁻¹ • v.2) :
    normWedgeSplitLorentzPair u v<0 ∧
      ∀w:ℝ×E,w≠0→normWedgeSplitLorentzPair u w=0→normWedgeSplitLorentzPair v w=0→
        0<normWedgeSplitLorentzPair w w := by
  let X := u.1⁻¹ • u.2
  let Y := v.1⁻¹ • v.2
  have xu : u.1 • X=u.2 := by unfold X;rw [smul_smul,mul_inv_cancel₀ u0.ne',one_smul]
  have yv : v.1 • Y=v.2 := by unfold Y;rw [smul_smul,mul_inv_cancel₀ v0.ne',one_smul]
  have x1 : ‖X‖=1 := by
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr u0),nu,inv_mul_cancel₀ u0.ne']
  have y1 : ‖Y‖=1 := by
    unfold Y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr v0),nv,inv_mul_cancel₀ v0.ne']
  have xSq : inner ℝ X X=1 := by rw [real_inner_self_eq_norm_sq,x1,one_pow]
  have ySq : inner ℝ Y Y=1 := by rw [real_inner_self_eq_norm_sq,y1,one_pow]
  have d : 0<‖X-Y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr sep))
  have sym : inner ℝ Y X=inner ℝ X Y := real_inner_comm X Y
  have lt : inner ℝ X Y<1 := by
    rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,xSq,ySq,sym] at d
    linarith only [d]
  refine ⟨?_,?_⟩
  · unfold normWedgeSplitLorentzPair
    rw [←xu,←yv,real_inner_smul_left,real_inner_smul_right]
    have F := mul_neg_of_pos_of_neg (mul_pos u0 v0) (sub_neg.mpr lt)
    linarith only [show -u.1*v.1+u.1*(v.1*inner ℝ X Y)=u.1*v.1*(inner ℝ X Y-1) by ring,F]
  · intro w non hu hv
    have innerU : inner ℝ X w.2=w.1 := by
      unfold normWedgeSplitLorentzPair at hu
      rw [←xu,real_inner_smul_left] at hu
      have h : u.1*(inner ℝ X w.2)=u.1*w.1 := by linarith only [hu]
      exact mul_left_cancel₀ u0.ne' h
    have innerV : inner ℝ Y w.2=w.1 := by
      unfold normWedgeSplitLorentzPair at hv
      rw [←yv,real_inner_smul_left] at hv
      have h : v.1*(inner ℝ Y w.2)=v.1*w.1 := by linarith only [hv]
      exact mul_left_cancel₀ v0.ne' h
    let Z := w.2-w.1 • X
    have zNon : Z≠0 := by
      intro h
      have eq : w.2=w.1 • X := sub_eq_zero.mp h
      have M := innerV
      rw [eq,real_inner_smul_right,sym] at M
      have p : w.1*(inner ℝ X Y-1)=0 := by linarith only [M]
      have h0 := (mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr lt.ne)
      apply non
      exact Prod.ext h0 (by rw [eq,h0,zero_smul];rfl)
    have id : normWedgeSplitLorentzPair w w=‖Z‖^2 := by
      unfold normWedgeSplitLorentzPair Z
      have zA : inner ℝ w.2 (w.1 • X)=w.1*w.1 := by
        rw [real_inner_smul_right,real_inner_comm X w.2,innerU]
      have zB : inner ℝ (w.1 • X) w.2=w.1*w.1 := by rw [real_inner_smul_left,innerU]
      have zC : inner ℝ (w.1 • X) (w.1 • X)=w.1*w.1 := by
        rw [real_inner_smul_left,real_inner_smul_right,xSq,mul_one]
      rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,zA,zB,zC]
      ring
    rw [id]
    exact sq_pos_of_pos (norm_pos_iff.mpr zNon)

end
end EMClassification
#print axioms EMClassification.norm_wedge_distinct_future_null_and_common_screen
