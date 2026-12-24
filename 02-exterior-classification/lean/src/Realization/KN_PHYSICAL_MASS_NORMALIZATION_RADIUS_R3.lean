import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5

/-! C30R L5484–5496: work only once at unit mass and restore
every physical M>0, with both strict and double roots tracked. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def knUnitMassParams (P:Parameters) : Parameters where
  M := 1
  spin := P.spin/P.M
  charge := P.charge/P.M
  mass_pos := zero_lt_one
  subextreme := by
    rw [div_pow,div_pow,←add_div,one_pow]
    exact (div_le_one (sq_pos_of_pos P.mass_pos)).mpr P.subextreme

theorem kn_physical_unit_mass_scaling_gap (P:Parameters) :
    gap P=P.M*gap (knUnitMassParams P) := by
  have S : P.M^2-P.spin^2-P.charge^2=
      P.M^2*(1-(P.spin/P.M)^2-(P.charge/P.M)^2) := by field_simp [P.mass_pos.ne']
  unfold gap
  rw [S,Real.sqrt_mul (sq_nonneg P.M),Real.sqrt_sq_eq_abs,abs_of_pos P.mass_pos]
  simp [knUnitMassParams]

theorem kn_physical_unit_mass_scaling_outer (P:Parameters) :
    outer P=P.M*outer (knUnitMassParams P) := by
  unfold outer
  rw [kn_physical_unit_mass_scaling_gap P]
  change P.M+P.M*gap (knUnitMassParams P)=P.M*(1+gap (knUnitMassParams P))
  ring

theorem kn_physical_unit_mass_scaling_radial_coefficients (P:Parameters) (r s:ℝ) :
    radialA P (P.M*r)=P.M^2*radialA (knUnitMassParams P) r ∧
      radialDelta P (P.M*r)=P.M^2*radialDelta (knUnitMassParams P) r ∧
      sigma P (P.M*r) s=P.M^2*sigma (knUnitMassParams P) r s := by
  simp only [radialDelta,sigma,radialA,knUnitMassParams]
  constructor
  · field_simp [P.mass_pos.ne']
  constructor <;> field_simp [P.mass_pos.ne']

theorem kn_physical_unit_mass_scaling_full_exterior (P:Parameters) (r:ℝ) :
    outer P<r ↔ outer (knUnitMassParams P)<r/P.M := by
  rw [lt_div_iff₀ P.mass_pos,mul_comm (outer (knUnitMassParams P)),←kn_physical_unit_mass_scaling_outer]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_physical_unit_mass_scaling_gap
#print axioms EMClassification.KNConverse.kn_physical_unit_mass_scaling_outer
#print axioms EMClassification.KNConverse.kn_physical_unit_mass_scaling_radial_coefficients
#print axioms EMClassification.KNConverse.kn_physical_unit_mass_scaling_full_exterior
