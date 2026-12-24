import integration_tod3.RestActualChargePhaseStationaryChart
import integration_tod3.RestActualUnitMassNormalizedTwist

/-! Choose exactly one global phase from the signed physical charge
pair of the same cofinal cut. Include zero charge without dividing
by zero. All moving rest-end reads use the same phase and chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

def restActualChargeNormalizingPhase (z : ℂ) : ℂ := by
  classical
  exact if z=0 then 1 else ⟨z.re/Real.sqrt (Complex.normSq z), -z.im/Real.sqrt (Complex.normSq z)⟩

theorem rest_mass_actual_single_phase_normalizes_signed_charge (z : ℂ) :
    Complex.normSq (restActualChargeNormalizingPhase z)=1 ∧
      restActualChargeNormalizingPhase z*z=(Real.sqrt (Complex.normSq z):ℂ) := by
  classical
  by_cases h : z=0
  · subst z
    simp [restActualChargeNormalizingPhase]
  let β := Real.sqrt (Complex.normSq z)
  have β0 : 0<β := Real.sqrt_pos.2 (Complex.normSq_pos.mpr h)
  have B : β^2=z.re*z.re+z.im*z.im := by
    unfold β
    rw [Real.sq_sqrt (Complex.normSq_nonneg z),Complex.normSq_apply]
  have E : restActualChargeNormalizingPhase z=(⟨z.re/β, -z.im/β⟩ : ℂ) := ite_eq_right h
  rw [E]
  constructor
  · rw [Complex.normSq_apply]
    change (z.re/β)*(z.re/β)+(-z.im/β)*(-z.im/β)=1
    field_simp [β0.ne']
    nlinarith only [B]
  · apply Complex.ext
    · rw [Complex.mul_re,Complex.ofReal_re]
      change (z.re/β)*z.re-(-z.im/β)*z.im=β
      field_simp [β0.ne']
      nlinarith only [B]
    · rw [Complex.mul_im,Complex.ofReal_im]
      change (z.re/β)*z.im+(-z.im/β)*z.re=0
      ring

theorem rest_mass_actual_true_unit_mass_and_one_phase_from_same_physical_ends
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M0 : 0<M)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (a : ℝ) (aS : S<a) (a0 : 0<a) :
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
    let charge := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M:ℂ)
    let q := restActualChargeNormalizingPhase charge
    let β := Real.sqrt (Complex.normSq charge)
    let q0 := (rest_mass_actual_single_phase_normalizes_signed_charge charge).1
    let U := (C.toActualMassUnits M M0).toActualChargePhase q q0
    let Ψ := (Q.toActualMassUnits M M0).toActualChargePhase q q0
    0≤β ∧
      ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r) →
        Tendsto (fun r : ℝ=>(r:ℂ)*(U.ernst Ψ.ψ (restTimeWrittenSlice (τ/M) (x r))-1)) atTop (𝓝 (-2:ℂ)) ∧
        Tendsto (fun r : ℝ=>(r:ℂ)*U.complexPotential (restTimeWrittenSlice (τ/M) (x r))) atTop (𝓝 (β:ℂ)) := by
  intro Qe Qm charge q β q0 U Ψ
  refine ⟨Real.sqrt_nonneg _,fun x radius=>?_⟩
  let C₀ := C.toActualMassUnits M M0
  let T₀ := Q.toActualMassUnits M M0
  let z := fun r=>restTimeWrittenSlice (τ/M) (x r)
  have Ue (r : ℝ) : U.ernst Ψ.ψ (z r)=C₀.ernst T₀.ψ (z r) :=
    (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C₀ q q0 T₀.ψ (z r)).2
  have Up (r : ℝ) : U.complexPotential (z r)=q*C₀.complexPotential (z r) :=
    (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C₀ q q0 T₀.ψ (z r)).1
  have H := rest_mass_actual_normalized_chart_has_physical_mass_and_charge_monopoles L Q tail M M0 adm x radius a aS a0
  refine ⟨H.1.congr (fun r=>by change (r:ℂ)*(C₀.ernst T₀.ψ (z r)-1)=(r:ℂ)*(U.ernst Ψ.ψ (z r)-1); rw [Ue]),?_⟩
  have B : q*charge=(β:ℂ) := (rest_mass_actual_single_phase_normalizes_signed_charge charge).2
  have A := H.2.const_mul q
  change Tendsto (fun r : ℝ=>q*((r:ℂ)*C₀.complexPotential (z r))) atTop (𝓝 (q*charge)) at A
  rw [B] at A
  exact A.congr (fun r=>by
    change q*((r:ℂ)*C₀.complexPotential (z r))=(r:ℂ)*U.complexPotential (z r)
    rw [Up,mul_left_comm])

#print axioms rest_mass_actual_single_phase_normalizes_signed_charge
#print axioms rest_mass_actual_true_unit_mass_and_one_phase_from_same_physical_ends
end
end EMClassification.Tod3.RestHarmonic
