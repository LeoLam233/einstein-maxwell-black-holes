import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! The true two null conormals have one common tangent graph. This
derivation keeps the actual vertical gap derivative; no second tangent
plane or abstract normal identification is assumed. -/
namespace EMClassification.CornerHessian
open Set Function
noncomputable section
set_option autoImplicit false
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_corner_two_sheet_conormals_read_common_tangent
    (plus minus:(Y×ℝ)→L[ℝ]ℝ) (dz dt:Y→L[ℝ]ℝ)
    (edgePlus:∀x:Y,plus (x,dz x)=dt x)
    (edgeMinus:∀x:Y,minus (x,dz x)=dt x)
    (vertical:plus (0,1)≠minus (0,1))
    (x:Y) (z t:ℝ) (Nplus:t=plus (x,z)) (Nminus:t=minus (x,z)) :
    (z,t)=(dz x,dt x) := by
  have q (L:(Y×ℝ)→L[ℝ]ℝ) :
      L (x,z)-L (x,dz x)=(z-dz x)*L (0,1) := by
    rw [←map_sub]
    have j : ((x,z):Y×ℝ)-(x,dz x)=(z-dz x) • ((0,1):Y×ℝ) := by
      ext <;> simp [sub_self]
    rw [j,map_smul,smul_eq_mul]
  have p := q plus
  have m := q minus
  rw [←Nplus,edgePlus x] at p
  rw [←Nminus,edgeMinus x] at m
  have h : (z-dz x)*(plus (0,1)-minus (0,1))=0 := by linarith only [p,m]
  have zz := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr vertical))
  exact Prod.ext zz (by rw [Nplus,zz,edgePlus])

end
end EMClassification.CornerHessian
#print axioms EMClassification.CornerHessian.original_corner_two_sheet_conormals_read_common_tangent
