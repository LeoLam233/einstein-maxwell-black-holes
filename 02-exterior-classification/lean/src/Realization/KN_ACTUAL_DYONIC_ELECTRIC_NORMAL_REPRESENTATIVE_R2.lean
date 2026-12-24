
import TOD2_REALIZATION_KN_ORIGINAL_DYONIC_DUALITY_ANGLE_R2
import TOD2_REALIZATION_KN_ACTUAL_SQUARE_IS_PUBLISHED_MODEL_R3
import TOD2_REALIZATION_KN_ACTUAL_UNIFORM_INGRESS_RADIUS_FROM_TRUE_ROOT
import TOD2_REALIZATION_KN_CHARGE_PHASE_NORMALIZATION_R2

/-! The electric representative is chosen from the original
dyonic parameters, preserving the exact radial and angular geometry. -/
namespace EMClassification.KNParameters
open KNConverse
noncomputable section
set_option autoImplicit false

def originalActualElectricRepresentative (p:KNParameters) : KNParameters where
  mass:=p.mass
  spin:=p.spin
  electric:=Real.sqrt p.qsq
  magnetic:=0
  mass_pos:=p.mass_pos
  spin_nonneg:=p.spin_nonneg
  discriminant_nonneg:=by
    rw [Real.sq_sqrt (by unfold qsq;positivity)]
    unfold qsq
    linarith only [p.discriminant_nonneg]

theorem original_actual_electric_representative_keeps_physical_radial_charge_parameter (p:KNParameters) :
    (originalActualElectricRepresentative p).toPhysicalConverse.charge=
      physicalTotalKNCharge p.electric p.magnetic := by
  change Real.sqrt ((Real.sqrt p.qsq)^2+(0:ℝ)^2)=Real.sqrt (p.electric^2+p.magnetic^2)
  rw [Real.sq_sqrt (by unfold qsq;positivity),zero_pow (by decide),add_zero]
  rfl

theorem original_actual_electric_representative_one_same_signed_rotation (p:KNParameters) :
    let q:=originalActualElectricRepresentative p
    ∃θ:ℝ,p.electric=q.electric*Real.cos θ∧p.magnetic=q.electric*Real.sin θ :=
  kn_actual_original_dyonic_single_angle p.electric p.magnetic

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.original_actual_electric_representative_keeps_physical_radial_charge_parameter
#print axioms EMClassification.KNParameters.original_actual_electric_representative_one_same_signed_rotation
