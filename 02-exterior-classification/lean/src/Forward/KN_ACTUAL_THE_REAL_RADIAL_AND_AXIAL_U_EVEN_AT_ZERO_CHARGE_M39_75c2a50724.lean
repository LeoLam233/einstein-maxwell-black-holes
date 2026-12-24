import integration_tod3.RecoveryActualPrescribedTrueProductRotation
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_DEVELOPED_SHIFT_AND_ITS_PHYSICAL_CURL_DETERMINE_ONE_GLOBAL_SIGNED_SPIN_AXIS_AND_ALL_ANGULAR_HEIGHTS_M33
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_AXIAL_VECTOR_ITS_HEIGHT_AND_ITS_SIGNED_AZIMUTHAL_SHIFT_USE_ONE_PROPER_CARTESIAN_ISOMETRY_M30

/-! At the true rotate-by-pi/2 endpoint the registered second scalar itself
defines p and b. Neither the Ernst formula nor a nonzero charge is an extra
source input. It holds off and on the rotational axis. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryRicci StationaryTransform KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
local notation "E" => SpaceTimeModel

def knActualOriginalReducedSecondPotential (Er:E→ℂ) (x:E):ℂ:=
  manuscriptV₂ Er (sinAngle (Real.pi/2)) x/chiAngle (originalU Er x) (Real.pi/2)

theorem kn_actual_the_original_registered_second_potential_fixes_the_Ernst_denominator_from_its_REAL_signed_components
    (Er:E→ℂ) (x:E) (un:originalU Er x≠0):
    let z:=knActualOriginalReducedSecondPotential Er x
    let p:= -z.re
    let b:=z.im
    originalU Er x=(Complex.mk (1+p) (-b))⁻¹ := by
  intro z p b
  let U:=originalU Er x
  have form:z= -(1-U)/U:=by
    change -(sinAngle (Real.pi/2))*(1-U)/chiAngle U (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have denom:Complex.mk (1+p) (-b)=1-z:=by
    apply Complex.ext <;> simp [p,b,sub_eq_add_neg]
  have eq:1-z=U⁻¹:=by
    rw [form]
    field_simp [show U≠0 from un];ring
  rw [denom,eq,inv_inv]

theorem kn_actual_on_the_true_round_radial_chart_the_full_original_Ernst_and_its_axial_imaginary_part_follow_from_the_one_registered_second_potential
    (Er:E→ℂ) (x:E) (a θ:ℝ) (un:originalU Er x≠0)
    (rad: -(knActualOriginalReducedSecondPotential Er x).re=axisRead 1 x-1)
    (ax:(knActualOriginalReducedSecondPotential Er x).im= -a*Real.cos θ):
    originalU Er x=(Complex.mk (axisRead 1 x) (a*Real.cos θ))⁻¹ := by
  have h:=kn_actual_the_original_registered_second_potential_fixes_the_Ernst_denominator_from_its_REAL_signed_components Er x un
  change originalU Er x=(Complex.mk (1+(-(knActualOriginalReducedSecondPotential Er x).re))
    (-(knActualOriginalReducedSecondPotential Er x).im))⁻¹ at h
  rw [rad,ax] at h
  rw [show 1+(axisRead 1 x-1)=axisRead 1 x by ring,show -(-a*Real.cos θ)=a*Real.cos θ by ring] at h
  exact h

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_the_true_round_radial_chart_the_full_original_Ernst_and_its_axial_imaginary_part_follow_from_the_one_registered_second_potential
