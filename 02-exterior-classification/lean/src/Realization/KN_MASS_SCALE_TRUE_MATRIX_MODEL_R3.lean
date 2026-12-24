import TOD2_REALIZATION_KN_PHYSICAL_MASS_NORMALIZATION_RADIUS_R3
import TOD2_REALIZATION_KN_ORIGINAL_ORIENTED_COFRAME_R4
import Mathlib.Tactic

/-! Unit conversion τ↦τ/M, r↦r/M keeps exactly the original
physical line element, with its true two covariant slots.
The radius and azimuthal coframe factors are different. -/
namespace EMClassification.KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

def knPhysicalMassScaleJacobian (M:ℝ) : Mat := Matrix.diagonal ![M⁻¹,M⁻¹,1,1]

theorem kn_physical_mass_scale_same_coframe
    (P:Parameters) (r s:ℝ) :
    let Q := knUnitMassParams P
    let J := knPhysicalMassScaleJacobian P.M
    knOrientedPhaseCoframe (radialA Q r) Q.spin s*J=
      Matrix.diagonal ![P.M⁻¹,P.M⁻¹,1,(P.M^2)⁻¹]*
        knOrientedPhaseCoframe (radialA P (P.M*r)) P.spin s := by
  have E := kn_physical_unit_mass_scaling_radial_coefficients P r s
  dsimp only
  rw [E.1]
  ext i j
  simp only [knPhysicalMassScaleJacobian,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [knOrientedPhaseCoframe,knUnitMassParams,div_eq_mul_inv] <;>
    field_simp [P.mass_pos.ne']

theorem kn_physical_mass_scaled_same_original_KN_metric
    (P:Parameters) (r s:ℝ) :
    let Q := knUnitMassParams P
    let J := knPhysicalMassScaleJacobian P.M
    let old := knSamePhysicalMetric (radialA Q r) Q.spin s (radialDelta Q r) (sigma Q r s)
    (P.M^2) • (J.transpose*old*J)=
      knSamePhysicalMetric (radialA P (P.M*r)) P.spin s (radialDelta P (P.M*r)) (sigma P (P.M*r) s) := by
  let Q := knUnitMassParams P
  let J := knPhysicalMassScaleJacobian P.M
  let C : Mat := Matrix.diagonal ![P.M⁻¹,P.M⁻¹,1,(P.M^2)⁻¹]
  let N := knOrientedPhaseCoframe (radialA Q r) Q.spin s
  let A := knOrientedPhaseCoframe (radialA P (P.M*r)) P.spin s
  let d := radialDelta Q r
  let σ := sigma Q r s
  let D : Mat := Matrix.diagonal ![-(d/σ),σ/d,σ/s,s/σ]
  let B : Mat := Matrix.diagonal ![-(radialDelta P (P.M*r)/sigma P (P.M*r) s),
    sigma P (P.M*r) s/radialDelta P (P.M*r),sigma P (P.M*r) s/s,s/sigma P (P.M*r) s]
  have e : N*J=C*A := kn_physical_mass_scale_same_coframe P r s
  have rad := kn_physical_unit_mass_scaling_radial_coefficients P r s
  have b : (P.M^2) • (C.transpose*D*C)=B := by
    unfold C D B
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,rad.2.1,rad.2.2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [smul_eq_mul,div_eq_mul_inv] <;>
      field_simp [P.mass_pos.ne'] <;> rfl
  change (P.M^2) • (J.transpose*(N.transpose*D*N)*J)=A.transpose*B*A
  calc
    _=(P.M^2) • ((N*J).transpose*D*(N*J)) := by rw [Matrix.transpose_mul]; congr 1;noncomm_ring
    _=(P.M^2) • ((C*A).transpose*D*(C*A)) := by rw [e]
    _=A.transpose*((P.M^2) • (C.transpose*D*C))*A := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      noncomm_ring
    _=_ := by rw [b]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_physical_mass_scale_same_coframe
#print axioms EMClassification.KNConverse.kn_physical_mass_scaled_same_original_KN_metric
