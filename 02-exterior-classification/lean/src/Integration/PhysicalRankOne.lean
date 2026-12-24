import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EMClassification.StationaryRotation

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Public C30R transform: the physical w is a fibre covector,
    T the true stationary tangent, D=χ χ̄. No division by f. -/
noncomputable def rankOne (T : E) (w : E →ₗ[ℝ] ℝ) (D : ℝ) (v : E) : E :=
  v + (w v / D) • T

noncomputable def rankOneInv (T : E) (w : E →ₗ[ℝ] ℝ) (v : E) : E :=
  v - w v • T

theorem rank_one_left_inv (T : E) (w : E →ₗ[ℝ] ℝ) {D : ℝ}
    (hD : D ≠ 0) (hw : w T = 1-D) :
    Function.LeftInverse (rankOneInv T w) (rankOne T w D) := by
  intro v
  have h : w v + (w v / D) * (1-D) = w v / D := by field_simp [hD]; ring
  unfold rankOneInv rankOne
  rw [map_add,map_smul,smul_eq_mul,hw,h,add_sub_cancel_right]

theorem rank_one_right_inv (T : E) (w : E →ₗ[ℝ] ℝ) {D : ℝ}
    (hD : D ≠ 0) (hw : w T = 1-D) :
    Function.RightInverse (rankOneInv T w) (rankOne T w D) := by
  intro v
  have h : (w v - w v * (1-D)) / D = w v := by field_simp [hD]; ring
  unfold rankOneInv rankOne
  rw [map_sub,map_smul,smul_eq_mul,hw,h,sub_add_cancel]

theorem rank_one_on_stationary (T : E) (w : E →ₗ[ℝ] ℝ) {D : ℝ}
    (hD : D ≠ 0) (hw : w T = 1-D) :
    rankOne T w D T = (1/D) • T := by
  have h : 1 + (1-D)/D = 1/D := by field_simp [hD]; ring
  unfold rankOne
  rw [hw]
  calc
    _ = ((1 : ℝ) + (1-D)/D) • T := by rw [add_smul, one_smul]
    _ = _ := by rw [h]

/-- Pointwise pullback of the actual alternating form. This is not
    naturality under a coordinate map. It is the exact additional
    wedge term whose exterior derivative is computed in the source. -/
theorem rank_one_pull_two_form (T : E) (w : E →ₗ[ℝ] ℝ) {D : ℝ}
    (hD : D ≠ 0) (Z : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (skew : ∀ x y, Z x y = -Z y x) (v q : E) :
    Z (rankOne T w D v) (rankOne T w D q) =
      Z v q + (w v * Z T q - w q * Z T v)/D := by
  have zero : Z T T = 0 := by linarith [skew T T]
  simp only [rankOne,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,zero,
    mul_zero,add_zero]
  rw [skew v T]
  field_simp [hD]
 ; ring

end
end EMClassification.StationaryRotation
#print axioms EMClassification.StationaryRotation.rank_one_left_inv
#print axioms EMClassification.StationaryRotation.rank_one_right_inv
#print axioms EMClassification.StationaryRotation.rank_one_on_stationary
#print axioms EMClassification.StationaryRotation.rank_one_pull_two_form
