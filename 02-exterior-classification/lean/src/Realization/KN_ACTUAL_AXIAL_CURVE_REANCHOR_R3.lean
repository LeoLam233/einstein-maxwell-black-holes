import TOD2_REALIZATION_KN_ACTUAL_TWO_WAY_RADIAL_PATH_R9

/-! Reanchor the actual sphere rotation at a specified parameter
without changing any of its genuine angular velocities. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem kn_actual_anchored_axial_curve_has_same_native_first_jet
    (θ:ℝ→ℝ) (w:ℝ→ℝ) (a:ℝ) (n₀:KNUnitDirection)
    (C:Continuous θ) (S:Set ℝ) (D:∀t∈S,HasDerivAt θ (w t) t) :
    ∃ n:ℝ→KNUnitDirection,Continuous n∧n a=n₀∧
      (∀t,actualAxisSquare (n t).val=actualAxisSquare n₀.val) ∧
      ∀t∈S,∀i:Fin 3,HasDerivAt (fun u=>(n u).val i)
        (w t*actualAxisTangent (n t).val i) t := by
  let α := fun t:ℝ=>θ t-θ a
  let n := fun t:ℝ=>knRotateUnitDirection (α t) n₀
  have αC : Continuous α := C.sub continuous_const
  have Sin : Continuous (fun t:ℝ=>Real.sin (α t)):=Real.continuous_sin.comp αC
  have Cos : Continuous (fun t:ℝ=>Real.cos (α t)):=Real.continuous_cos.comp αC
  have row (i:Fin 3) : Continuous (fun t:ℝ=>knActualAxialRotation (α t) n₀.val i) := by
    fin_cases i
    · exact (Cos.mul continuous_const).sub (Sin.mul continuous_const)
    · exact (Sin.mul continuous_const).add (Cos.mul continuous_const)
    · exact continuous_const
  have nC : Continuous n := by
    unfold n knRotateUnitDirection
    exact (continuous_pi row).subtype_mk _
  have na : n a=n₀ := by
    change knRotateUnitDirection (θ a-θ a) n₀=n₀
    rw [sub_self,kn_actual_unit_direction_rotation_zero]
  refine ⟨n,nC,na,fun t=>kn_actual_rotating_axis_square_fixed (α t) n₀.val,?_⟩
  intro t T i
  have R : HasDerivAt α (w t) t :=(D t T).sub_const (θ a)
  exact kn_actual_axis_rotated_component_derivative α t (w t) R n₀.val i

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_anchored_axial_curve_has_same_native_first_jet
