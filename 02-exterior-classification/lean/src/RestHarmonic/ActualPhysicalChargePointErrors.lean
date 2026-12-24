import integration_tod3.RestActualFarChargeUniform
import integration_tod3.RestActualBothChargeCyclicPrice

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_two_form_slot_le_all_size
    (F : Matrix Ix4 Ix4 ℝ) (a b : Ix4) :
    |F a b|≤restMaxwellAllSlotSize F := by
  unfold restMaxwellAllSlotSize
  exact (Finset.single_le_sum (fun j _=>abs_nonneg (F a j)) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg (F i j))) (Finset.mem_univ a))

theorem rest_actual_cyclic_slot_le_all_size (F : Cov2) (z : SpaceTimeModel) (i : Ix3) :
    |restActualCyclicSpatial F z i|≤restMaxwellAllSlotSize (F z) := by
  fin_cases i
  · exact rest_actual_two_form_slot_le_all_size (F z) 2 3
  · exact rest_actual_two_form_slot_le_all_size (F z) 3 1
  · exact rest_actual_two_form_slot_le_all_size (F z) 1 2

/-! The physical same-oriented sphere components differ from
the potential first derivatives by one further inverse radius.
The original signed electric and magnetic fields are both used. -/
theorem rest_actual_far_oriented_two_charge_component_errors
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R≥1,∃ A≥0,∀ x : SpaceModel,R<‖x‖→∀ i : Ix3,
      let z := restTimeWrittenSlice τ x
      let σ := C.orientation
      let B := restWrittenSignedDual σ C.metric C.faraday
      |σ*restActualCyclicSpatial C.faraday z i-graphDir (endUnitAxis i) (C.state τ (.inr true)) x|≤A/‖x‖^3 ∧
      |σ*restActualCyclicSpatial B z i+graphDir (endUnitAxis i) (C.state τ (.inr false)) x|≤A/‖x‖^3 := by
  obtain ⟨R₀,R₁,K,K0,H⟩ := rest_actual_far_two_physical_Faraday_and_dual_rates L tail
  let R := max R₀ S
  let A := K^3*(K+1)+K^2
  have A0 : 0≤A := by unfold A; positivity
  refine ⟨R,R₁.trans (le_max_left _ _),A,A0,?_⟩
  intro x hx i
  let z := restTimeWrittenSlice τ x
  let σ := C.orientation
  let B := restWrittenSignedDual σ C.metric C.faraday
  let ρ := Real.sqrt (-(C.metric z).det)
  let r := ‖x‖
  have zV : z∈V := tail x ((le_max_right _ _).trans_lt hx)
  have r0 : 0<r := zero_lt_one.trans_le (R₁.trans ((le_max_left _ _).trans_lt hx).le)
  obtain ⟨hQ,hDef,hρ,hρ1,hF,hB⟩ := H x ((le_max_left _ _).trans_lt hx)
  change |ρ-1|≤K/r at hρ1
  have P (U : Cov2) (hU : restMaxwellAllSlotSize (U z)≤K/r^2) :
      K*(K/r*(K+1)*restMaxwellAllSlotSize (U z))≤(K^3*(K+1))/r^3 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hU (by positivity : 0≤K/r*(K+1))) K0).trans_eq ?_
    field_simp [r0.ne']
  have F := rest_actual_two_charge_slots_read_same_potential_gradients C z zV K (K/r) K K0 i hQ hDef hρ
  have H (U : Cov2) (hU : restMaxwellAllSlotSize (U z)≤K/r^2) :
      |(1-ρ)*(σ*restActualCyclicSpatial U z i)|≤K^2/r^3 := by
    have σ1 : |σ|=1 := by rcases C.sign with H | H <;> simp [σ,H]
    rw [abs_mul,abs_mul,σ1,one_mul,abs_sub_comm]
    refine (mul_le_mul hρ1 ((rest_actual_cyclic_slot_le_all_size U z i).trans hU)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [r0.ne']
  have Ee := rest_actual_stationary_spatial_jet_same_state C τ x zV (i,Sum.inr false)
  have Em := rest_actual_stationary_spatial_jet_same_state C τ x zV (i,Sum.inr true)
  change chartPartial C.electric z i.succ=graphDir (endUnitAxis i) (C.state τ (.inr false)) x at Ee
  change chartPartial C.magnetic z i.succ=graphDir (endUnitAxis i) (C.state τ (.inr true)) x at Em
  dsimp only at F
  rw [Ee,Em] at F
  refine ⟨?_,?_⟩
  · let j := graphDir (endUnitAxis i) (C.state τ (.inr true)) x
    let W := restActualCyclicSpatial C.faraday z i
    change |σ*W-j|≤A/r^3
    rw [show σ*W-j=(ρ*σ*W-j)+(1-ρ)*(σ*W) by ring]
    exact ((abs_add_le ..).trans (add_le_add (F.1.trans (P C.faraday hF)) (H C.faraday hF))).trans_eq
      (by unfold A; ring)
  · let j := graphDir (endUnitAxis i) (C.state τ (.inr false)) x
    let W := restActualCyclicSpatial B z i
    change |σ*W+j|≤A/r^3
    rw [show σ*W+j=(ρ*σ*W+j)+(1-ρ)*(σ*W) by ring]
    exact ((abs_add_le ..).trans (add_le_add (F.2.trans (P B hB)) (H B hB))).trans_eq (by unfold A; ring)

#print axioms rest_actual_two_form_slot_le_all_size
#print axioms rest_actual_far_oriented_two_charge_component_errors
end
end EMClassification.Tod3.RestHarmonic