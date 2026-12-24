import MODEL_FOUNDATION_R3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The genuine fixed-axis rotation on the unit directions
in the published Kerr–Newman model. It works across both poles,
not just an angular φ chart. -/
namespace EMClassification.KNConverse
open scoped Real BigOperators
noncomputable section
set_option autoImplicit false

abbrev KNUnitDirection := {n:Spatial // spatialDot n n=1}

def knActualAxialRotation (α:ℝ) (n:Spatial) : Spatial :=
  ![Real.cos α*n 0-Real.sin α*n 1,Real.sin α*n 0+Real.cos α*n 1,n 2]

theorem kn_actual_axis_rotation_norm_eq (α:ℝ) (n:Spatial) :
    spatialDot (knActualAxialRotation α n) (knActualAxialRotation α n)=spatialDot n n := by
  unfold spatialDot
  simp [knActualAxialRotation,Fin.sum_univ_three]
  nlinarith only [Real.sin_sq_add_cos_sq α,
    congrArg (fun z:ℝ=>z*(n 0)^2) (Real.sin_sq_add_cos_sq α),
    congrArg (fun z:ℝ=>z*(n 1)^2) (Real.sin_sq_add_cos_sq α)]

def knRotateUnitDirection (a:ℝ) (n:KNUnitDirection) : KNUnitDirection :=
  ⟨knActualAxialRotation a n.val,(kn_actual_axis_rotation_norm_eq a n.val).trans n.property⟩

theorem kn_actual_unit_direction_rotation_add (a b:ℝ) (n:KNUnitDirection) :
    knRotateUnitDirection a (knRotateUnitDirection b n)=knRotateUnitDirection (a+b) n := by
  apply Subtype.ext
  funext i
  fin_cases i <;>
    simp [knRotateUnitDirection,knActualAxialRotation,Real.sin_add,Real.cos_add] <;> ring

theorem kn_actual_unit_direction_rotation_zero (n:KNUnitDirection) :
    knRotateUnitDirection 0 n=n := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [knRotateUnitDirection,knActualAxialRotation]

theorem kn_actual_unit_direction_rotation_continuous :
    Continuous (fun p:ℝ×KNUnitDirection=>knRotateUnitDirection p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  have V (i:Fin 3) : Continuous (fun p:ℝ×KNUnitDirection=>p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  intro i
  fin_cases i
  · exact ((Real.continuous_cos.comp continuous_fst).mul (V 0)).sub
      ((Real.continuous_sin.comp continuous_fst).mul (V 1))
  · exact ((Real.continuous_sin.comp continuous_fst).mul (V 0)).add
      ((Real.continuous_cos.comp continuous_fst).mul (V 1))
  · exact V 2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_unit_direction_rotation_add
#print axioms EMClassification.KNConverse.kn_actual_unit_direction_rotation_continuous
