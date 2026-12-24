import Mathlib.Analysis.InnerProductSpace.LinearMap
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! Finite alignment of the null limiting shift in C30R L401.
A single fixed orthogonal coordinate map sends its spatial part
to dz; the map is not chosen again at each far point. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4030
set_option maxHeartbeats 1350000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normEndHouseholder (w : E) : E→L[ℝ]E :=
  ContinuousLinearMap.id ℝ E-(2/‖w‖^2) • (innerSL ℝ w).smulRight w

theorem normEndHouseholder_apply (w x : E) :
    normEndHouseholder w x=x-(2*inner ℝ w x/‖w‖^2) • w := by
  change x-(2/‖w‖^2) • (inner ℝ w x • w)=_
  rw [smul_smul]
  congr 2
  ring

theorem norm_end_Householder_preserves_real_inner
    (w : E) (nw : w≠0) (x y : E) :
    inner ℝ (normEndHouseholder w x) (normEndHouseholder w y)=inner ℝ x y := by
  have ne : ‖w‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr nw)
  have p : inner ℝ w w=‖w‖^2 := real_inner_self_eq_norm_sq w
  have t : inner ℝ x w=inner ℝ w x := real_inner_comm w x
  rw [normEndHouseholder_apply,normEndHouseholder_apply,inner_sub_left,inner_sub_right,inner_sub_right]
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,t,p]
  field_simp [ne]
  ring

theorem norm_end_Householder_involutive (w : E) (nw : w≠0) :
    Function.Involutive (normEndHouseholder w) := by
  intro x
  have p : inner ℝ w w=‖w‖^2 := real_inner_self_eq_norm_sq w
  have n : ‖w‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr nw)
  rw [normEndHouseholder_apply,normEndHouseholder_apply,inner_sub_right,real_inner_smul_right,p]
  have O : 2*(inner ℝ w x-2*inner ℝ w x/‖w‖^2*‖w‖^2)/‖w‖^2=
      -(2*inner ℝ w x/‖w‖^2) := by field_simp [n];ring
  rw [O,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem norm_end_fixed_unit_spatial_alignment
    (u z : E) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    ∃Q:E→L[ℝ]E,Q u=z ∧
      (∀x y,inner ℝ (Q x) (Q y)=inner ℝ x y) ∧ Function.Involutive Q := by
  by_cases e : u=z
  · exact ⟨ContinuousLinearMap.id ℝ E,e,fun _ _=>rfl,fun _=>rfl⟩
  let w := u-z
  have nw : w≠0 := sub_ne_zero.mpr e
  have U : inner ℝ u u=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have Z : inner ℝ z z=1 := by rw [real_inner_self_eq_norm_sq,hz,one_pow]
  have P : ‖w‖^2=2*inner ℝ w u := by
    rw [←real_inner_self_eq_norm_sq]
    unfold w
    rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_sub_left,U,Z,real_inner_comm u z]
    ring
  have W : 2*inner ℝ w u/‖w‖^2=1 := div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr nw)) |>.mpr P.symm
  refine ⟨normEndHouseholder w,?_,norm_end_Householder_preserves_real_inner w nw,
    norm_end_Householder_involutive w nw⟩
  rw [normEndHouseholder_apply,W,one_smul]
  change u-(u-z)=z
  abel

end
end EMClassification
#print axioms EMClassification.norm_end_fixed_unit_spatial_alignment

