import integration_tod3.RestActualMassChargeNormalization
import integration_tod3.RestActualNormalizedChargePhysicalFlux
import integration_tod3.RestActualUnitMassADMSphere

/-! The actual one mass-normalization and one phase deliver the complete
same selected far-end receipt: ADM one, the physical electric and
magnetic sphere charges β and 0, and the earlier same ψ/Φ expansions. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

theorem rest_mass_actual_normalized_physical_charges_exact_beta_zero
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ S : ℝ)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M0 : 0<M) (a : ℝ) (aS : S<a) (a0 : 0<a) :
    let e := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
    let m := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
    let charge := ((e:ℂ)-Complex.I*(m:ℂ))/(M:ℂ)
    let q := restActualChargeNormalizingPhase charge
    let q0 := (rest_mass_actual_single_phase_normalizes_signed_charge charge).1
    let β := Real.sqrt (Complex.normSq charge)
    let N := (C.toActualMassUnits M M0).toActualChargePhase q q0
    ∀ r>0,S<M*r→
      restActualPhysicalOrientedFarSphericalAverage (N.twoForm true) (τ/M) N.orientation r=β ∧
      restActualPhysicalOrientedFarSphericalAverage (N.twoForm false) (τ/M) N.orientation r=0 := by
  intro e m charge q q0 β N r r0 rS
  let C₀ := C.toActualMassUnits M M0
  let r' := M*r
  have r'0 : 0<r' := mul_pos M0 r0
  have r''S : S/M<r := (div_lt_iff₀ M0).mpr (by rwa [mul_comm])
  have t' (x : SpaceModel) (hx : S/M<‖x‖) :
      restTimeWrittenSlice (τ/M) x∈(restActualMassCoordinateDilation M) ⁻¹' V := by
    change restActualMassCoordinateDilation M (restTimeWrittenSlice (τ/M) x)∈V
    rw [rest_mass_actual_dilation_of_real_slice M τ M0.ne']
    apply tail
    rw [norm_smul,Real.norm_of_nonneg M0.le]
    exact ((div_lt_iff₀ M0).mp hx).trans_eq (mul_comm ‖x‖ M)
  have U (b : Bool) :
      restActualPhysicalOrientedFarSphericalAverage (C₀.twoForm b) (τ/M) C₀.orientation r=
        M⁻¹*restActualPhysicalOrientedFarSphericalAverage (C.twoForm b) τ C.orientation r' :=
    rest_mass_actual_unit_mass_charge_is_exact_on_corresponding_sphere C τ r M M0 b
  have P (b : Bool) : restActualPhysicalOrientedFarSphericalAverage (C.twoForm b) τ C.orientation r'=
      restActualPhysicalOrientedFarSphericalAverage (C.twoForm b) τ C.orientation a :=
    rest_actual_same_closed_field_charge_constant_on_every_far_sphere C τ S tail b r' a rS aS r'0 a0
  have R := rest_mass_actual_charge_phase_is_exact_on_same_oriented_far_sphere C₀ (τ/M) (S/M) t'
    q q0 r r''S r0
  change ((restActualPhysicalOrientedFarSphericalAverage (N.twoForm true) (τ/M) N.orientation r:ℂ)-
    Complex.I*(restActualPhysicalOrientedFarSphericalAverage (N.twoForm false) (τ/M) N.orientation r:ℂ))=
    q*((restActualPhysicalOrientedFarSphericalAverage (C₀.twoForm true) (τ/M) C₀.orientation r:ℂ)-
      Complex.I*(restActualPhysicalOrientedFarSphericalAverage (C₀.twoForm false) (τ/M) C₀.orientation r:ℂ)) at R
  rw [U true,U false,P true,P false] at R
  have K : ((M⁻¹*e:ℝ):ℂ)-Complex.I*((M⁻¹*m:ℝ):ℂ)=charge := by
    unfold charge
    push_cast
    ring
  rw [show restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a=e from rfl,
    show restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a=m from rfl,
    K,(rest_mass_actual_single_phase_normalizes_signed_charge charge).2] at R
  have A := congrArg Complex.re R
  have B := congrArg Complex.im R
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero] at A
  simp only [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,zero_add,one_mul,zero_sub,neg_eq_zero] at B
  exact ⟨A,B⟩

theorem rest_mass_actual_unit_phase_does_not_change_actual_ADM
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (q : ℂ) (q0 : Complex.normSq q=1) :
    normOriginalADMSphereMass (normActualMetricOnRestCut (C.toActualChargePhase q q0) τ)=
      normOriginalADMSphereMass (normActualMetricOnRestCut C τ) := rfl

#print axioms rest_mass_actual_normalized_physical_charges_exact_beta_zero
#print axioms rest_mass_actual_unit_phase_does_not_change_actual_ADM
end
end EMClassification.Tod3.RestHarmonic
