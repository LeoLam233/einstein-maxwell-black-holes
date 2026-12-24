import integration_tod3.RecoveryActualTheRegisteredSecondPotentialForcesEveryStaticElectricLapseRowWithoutADifferentialAssumption

/-! The two scalar coordinates are not independent input fields:
p=-Re((U-1)/U), b=Im((U-1)/U) in the actual s=0 transformation.
The positive, zero-constant static branch forces the original
complex U to be the real inverse (1+N)^-1 on a full neighborhood.
This is exactly the germ needed to differentiate the true potential. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def actualRecoveryOriginalZeroAngleReducedPotential (U:ℂ) : ℂ:=(U-1)/U
def actualRecoveryOriginalNativePotentialP (U:ℂ) : ℝ:= -(actualRecoveryOriginalZeroAngleReducedPotential U).re
def actualRecoveryOriginalNativePotentialB (U:ℂ) : ℝ:=(actualRecoveryOriginalZeroAngleReducedPotential U).im

theorem actual_recovery_the_second_Ernst_potential_generates_its_own_native_p_b_phase
    (U:ℂ) (nz:U≠0) : U=(1+(actualRecoveryOriginalNativePotentialP U:ℂ)-
      (actualRecoveryOriginalNativePotentialB U:ℂ)*Complex.I)⁻¹ := by
  let z:=actualRecoveryOriginalZeroAngleReducedPotential U
  have val:(1:ℂ)+(actualRecoveryOriginalNativePotentialP U:ℂ)-
      (actualRecoveryOriginalNativePotentialB U:ℂ)*Complex.I=1-z:=by
    change 1+((-z.re:ℝ):ℂ)-(z.im:ℂ)*Complex.I=1-z
    calc
      _=1-((z.re:ℂ)+(z.im:ℂ)*Complex.I):=by push_cast;ring
      _=1-z:=by rw [Complex.re_add_im]
  rw [val]
  change U=(1-(U-1)/U)⁻¹
  have inverse:1-(U-1)/U=U⁻¹:=by field_simp [nz];ring
  rw [inverse,inv_inv]

theorem actual_recovery_native_potential_components_and_positive_original_static_scalar_identities_force_the_real_phase_germ
    (U:SpaceTimeModel→ℂ) (N:SpaceTimeModel→ℝ) (y:SpaceTimeModel) (β d₀:ℝ)
    (βn:0≤β) (d0:d₀=0) (cz:1-β^2-d₀^2=0)
    (near:∀ᶠ x in 𝓝 y,U x≠0 ∧ 0<N x ∧ 0<actualRecoveryOriginalNativePotentialP (U x) ∧
      (actualRecoveryOriginalNativePotentialP (U x))^2-(N x)^2=d₀^2 ∧
      (actualRecoveryOriginalNativePotentialB (U x))^2≤1-β^2-d₀^2) :
    (∀ᶠ x in 𝓝 y,U x=(((1+N x)⁻¹:ℝ):ℂ)) ∧
      actualRecoveryOriginalNativePotentialP (U y)=N y ∧ β=1 ∧ actualRecoveryOriginalNativePotentialB (U y)=0 := by
  have here (x:SpaceTimeModel) (hx:U x≠0 ∧ 0<N x ∧ 0<actualRecoveryOriginalNativePotentialP (U x) ∧
      (actualRecoveryOriginalNativePotentialP (U x))^2-(N x)^2=d₀^2 ∧
      (actualRecoveryOriginalNativePotentialB (U x))^2≤1-β^2-d₀^2) :=
    actual_recovery_positive_static_real_phase_and_transformation_scale_are_forced hx.2.1 hx.2.2.1 βn d0 hx.2.2.2.1 cz hx.2.2.2.2 (U x)
      (actual_recovery_the_second_Ernst_potential_generates_its_own_native_p_b_phase _ hx.1)
  have pt:=here y near.self_of_nhds
  exact ⟨near.mono (fun x hx=>(here x hx).2.2.2.1),pt.1,pt.2.1,pt.2.2.1⟩

#print axioms actual_recovery_the_second_Ernst_potential_generates_its_own_native_p_b_phase
#print axioms actual_recovery_native_potential_components_and_positive_original_static_scalar_identities_force_the_real_phase_germ
end
end EMClassification.Tod3.Recovery