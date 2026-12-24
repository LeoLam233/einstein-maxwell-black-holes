import TOD2_REALIZATION_KN_ACTUAL_AXIAL_ROTATION_PRESERVES_NATIVE_FIELDS_R2
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_R3
import TOD2_REALIZATION_KN_ACTUAL_DYONIC_PENCIL_TRUE_COLLAR_SHIFT_R4

/-! Differentiate the genuine signed time and azimuth correction
along one actual curve, including the rotating native sphere.
The result is exactly the physical principal radial shear velocity. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "L" => KNModelVelocity

theorem kn_actual_moving_axial_rotation_reads_all_true_derivatives
    (φ:ℝ→ℝ) (n:ℝ→Fin 3→ℝ) (t φ':ℝ) (n':Fin 3→ℝ)
    (D:HasDerivAt φ φ' t) (N:∀i,HasDerivAt (fun t=>n t i) (n' i) t) (i:Fin 3) :
    HasDerivAt (fun t=>knActualAxialRotation (φ t) (n t) i)
      (knActualAxialRotation (φ t) n' i+φ'*actualAxisTangent (knActualAxialRotation (φ t) (n t)) i) t := by
  have C : HasDerivAt (fun s=>Real.cos (φ s)) (-Real.sin (φ t)*φ') t:=
    (Real.hasDerivAt_cos (φ t)).comp t D
  have S : HasDerivAt (fun s=>Real.sin (φ s)) (Real.cos (φ t)*φ') t:=
    (Real.hasDerivAt_sin (φ t)).comp t D
  fin_cases i
  · apply ((C.mul (N 0)).sub (S.mul (N 1))).congr_deriv
    simp [knActualAxialRotation,actualAxisTangent]
    ring
  · apply ((S.mul (N 0)).add (C.mul (N 1))).congr_deriv
    simp [knActualAxialRotation,actualAxisTangent]
    ring
  · simpa [knActualAxialRotation,actualAxisTangent] using N 2

theorem kn_actual_signed_shear_native_velocity_reads_same_actual_five_variations
    (P:Parameters) (ε:ℝ) (τ r:ℝ→ℝ) (n:ℝ→Fin 3→ℝ) (t:ℝ) (v:L)
    (R:outer P<r t) (T:HasDerivAt τ v.1.1 t) (D:HasDerivAt r v.1.2 t)
    (N:∀i,HasDerivAt (fun s=>n s i) (v.2 i) t) :
    let φ:=fun s=> -ε*originalKNExteriorAzimuthCorrection P (r s)
    let n₀:=knActualAxialRotation (φ t) (n t)
    let w:=knNativeRotateVelocity (φ t) v+((-ε/radialDelta P (r t))*v.1.2) •
      knNativeSameRadialShearDirection P.spin (r t) n₀
    HasDerivAt (fun s=>τ s-ε*originalKNExteriorClockCorrection P (r s)) w.1.1 t∧
    HasDerivAt r w.1.2 t∧
    ∀i,HasDerivAt (fun s=>knActualAxialRotation (φ s) (n s) i) (w.2 i) t := by
  intro φ n₀ w
  have Dr := (kn_actual_clock_correction_has_original_derivative P (r t) R).comp t D
  have Da := (kn_actual_azimuth_correction_has_original_derivative P (r t) R).comp t D
  have Dφ : HasDerivAt φ (-ε*(P.spin/radialDelta P (r t)*v.1.2)) t:=Da.const_mul (-ε)
  refine ⟨?_,?_,?_⟩
  · apply (T.sub (Dr.const_mul ε)).congr_deriv
    simp [w,knNativeRotateVelocity,knNativeSameRadialShearDirection,radialA,div_eq_mul_inv,smul_eq_mul]
    ring
  · simpa [w,knNativeRotateVelocity,knNativeSameRadialShearDirection,smul_eq_mul] using D
  · intro i
    apply (kn_actual_moving_axial_rotation_reads_all_true_derivatives φ n t _ v.2 Dφ N i).congr_deriv
    simp [w,knNativeRotateVelocity,knNativeSameRadialShearDirection,n₀,div_eq_mul_inv,smul_eq_mul]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_moving_axial_rotation_reads_all_true_derivatives
#print axioms EMClassification.KNConverse.kn_actual_signed_shear_native_velocity_reads_same_actual_five_variations
