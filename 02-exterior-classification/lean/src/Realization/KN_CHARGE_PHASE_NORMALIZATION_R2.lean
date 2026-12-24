import TOD2_REALIZATION_KN_PHYSICAL_DYONIC_PHASE_ELECTROVAC_R3

/-! Physical charge phase for the *actual* convention F+i⋆F.
The same constant rotation sends the unit-real model pure electric
charge Q to prescribed Qe and Qm. If both vanish it is the identity. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def physicalTotalKNCharge (Qe Qm:ℝ) : ℝ := Real.sqrt (Qe^2+Qm^2)

def physicalKNChargePhase (Qe Qm:ℝ) : ℂ :=
  if physicalTotalKNCharge Qe Qm=0 then 1
  else ⟨Qe/physicalTotalKNCharge Qe Qm,-Qm/physicalTotalKNCharge Qe Qm⟩

theorem physical_total_charge_squared (Qe Qm:ℝ) :
    (physicalTotalKNCharge Qe Qm)^2=Qe^2+Qm^2 :=
  Real.sq_sqrt (by positivity)

theorem physical_KN_charge_phase_has_unit_norm_and_prescribed_pair (Qe Qm:ℝ) :
    let Q := physicalTotalKNCharge Qe Qm
    let q := physicalKNChargePhase Qe Qm
    Complex.normSq q=1 ∧ q.re*Q=Qe ∧ -q.im*Q=Qm := by
  let Q := physicalTotalKNCharge Qe Qm
  have square : Q^2=Qe^2+Qm^2 := physical_total_charge_squared Qe Qm
  change Complex.normSq (physicalKNChargePhase Qe Qm)=1 ∧
    (physicalKNChargePhase Qe Qm).re*Q=Qe ∧ -(physicalKNChargePhase Qe Qm).im*Q=Qm
  by_cases h:Q=0
  · have e : Qe=0 := by
      by_contra H
      nlinarith only [square,h,sq_pos_of_ne_zero H,sq_nonneg Qm]
    have m : Qm=0 := by
      by_contra H
      nlinarith only [square,h,sq_pos_of_ne_zero H,sq_nonneg Qe]
    have z : physicalKNChargePhase Qe Qm=1 := by
      simp [physicalKNChargePhase,show physicalTotalKNCharge Qe Qm=0 from h]
    rw [z]
    simp [h,e,m]
  · have t : physicalKNChargePhase Qe Qm=⟨Qe/Q,-Qm/Q⟩ := by
      simp [physicalKNChargePhase,show physicalTotalKNCharge Qe Qm≠0 from h,Q]
    rw [t]
    constructor
    · change (Qe/Q)*(Qe/Q)+(-Qm/Q)*(-Qm/Q)=1
      field_simp [h]
      linear_combination -square
    constructor
    · change (Qe/Q)*Q=Qe
      field_simp [h]
    · change -(-Qm/Q)*Q=Qm
      field_simp [h]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.physical_total_charge_squared
#print axioms EMClassification.KNConverse.physical_KN_charge_phase_has_unit_norm_and_prescribed_pair
