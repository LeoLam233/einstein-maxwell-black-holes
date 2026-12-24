import TOD2_FORWARD_KN_ACTUAL_GENUINE_REGISTERED_PAIRED_COST_AND_THREE_PHYSICAL_RADIAL_ELECTRIC_READS_GIVE_BOTH_ROUND_MAXWELL_FORMS_M34

/-! One measured normal tetrad suffices. No agreement of a supplied
spin cost in every independently chosen normal frame is required. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryTransform StationaryRicci SpinClifford SpinEnd PairedGeometry
  RestHarmonic EMClassification.PairedFlux KNConverse ChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_single_true_oriented_tetrad_and_its_own_original_spin_cost_recover_the_round_Maxwell_and_Einstein_equations
    (Ω:Set E) (g:Cov2) (Epot Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Epot Φ F H)
    (w:E→StationaryTransform.V4) (wSm:∀i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT:∀y∈Ω,w y 0=1-registeredAngleD (originalU Epot) (Real.pi/2) y)
    (wC:∀y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=registeredPrimitiveTheta (originalU Epot) H 0 y)
    (x:E) (hx:x∈Ω) (un:originalU Epot x≠0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Epot
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let N:=restMassTrueGraphLapse G x
    let n:=restMassTrueGraphNormal G x
    let E₂:=fun v=> -frameTwoEval (readRealTwo B x) n.ofLp v
    N≠0 → ∀(J:FourMatrix) (S:ActualPairSlot),
    ηLorentzFour=J.transpose*G x*J → 0<s*J.det → J 0 0=N⁻¹ → (∀i:Ix3,J 0 i.succ=0) →
    J *ᵥ frameUnit 0=n.ofLp → defectQuadratic S=0 →
    (∀i:Ix3,S.E₁ i= -((J.transpose*readRealTwo A x*J) 0 i.succ)) →
    (∀i:Ix3,S.B₁ i= -((J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ)) →
    (∀i:Ix3,S.magnetic i= -((J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ)) →
    (∀i:Ix3,axisRead 1 (eAxis i.succ)=N*E₂ (frameUnit i.succ)) →
    A x=0 ∧ readRealTwo A x=0 ∧ readRealTwo B x=actualKNSeedElectricTwo ∧ IsWrittenSelfDual G A x ∧
      IsWrittenSelfDual G B x ∧ (∀i j,ricci G x i j=2*emStress G (readRealTwo B) x i j) := by
  intro U W G A B N n E₂ N0 J S gj orient j0 jS jn zero e₁ b₁ b₂ rad
  obtain ⟨phys,hd₁,hd₂,sa,sb⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals
    Ω g Epot Φ F H P w wSm wT wC x hx un
  obtain ⟨_,ez,bz,_,mz⟩:=actual_same_paired_defect_zero_erases_original_fields S zero
  have er (i:Ix3):(J.transpose*readRealTwo A x*J) 0 i.succ=0:=by
    have t:=e₁ i;rw [ez,Pi.zero_apply] at t;linarith only [t]
  have br (i:Ix3):(J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ=0:=by
    have t:=b₁ i;rw [bz,Pi.zero_apply] at t;linarith only [t]
  have cr (i:Ix3):(J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ=0:=by
    have t:=b₂ i;rw [mz,Pi.zero_apply] at t;linarith only [t]
  have skewR (D:E→Two) (sk:skew (D x)) (i j:Ix4):readRealTwo D x i j= -readRealTwo D x j i:=congrArg Complex.re (sk i j)
  have ar:=actual_recovery_first_zero_from_original_normal_fields (G x) _ J s sgn phys.1.1 orient gj (skewR A sa) er br
  have az:=actual_recovery_selfdual_real_zero_forces_entire_original_complex_field_zero G A x hd₁ ar
  have elec (v z:Ix4→ℝ):frameTwoEval (readRealTwo B x) v z= -N*(v 0*E₂ z-z 0*E₂ v):=by
    have t:=actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric
      (G x) (readRealTwo B x) J s N sgn phys.1.1 orient gj (skewR B sb) N0 j0 jS cr v z
    simpa only [jn] using t
  refine ⟨az,ar,kn_actual_three_genuine_radial_normal_E_slots_and_the_same_true_wedge_yield_the_full_oriented_seed
    (readRealTwo B) x N E₂ elec rad,hd₁,hd₂,?_⟩
  intro i j
  have e:=phys.1.2.1 i j
  change ricci G x i j=2*(emStress G (readRealTwo A) x i j+emStress G (readRealTwo B) x i j) at e
  have a0:emStress G (readRealTwo A) x i j=0:=by simp [emStress,raiseTwo,ar]
  simpa only [a0,zero_add] using e

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_true_oriented_tetrad_and_its_own_original_spin_cost_recover_the_round_Maxwell_and_Einstein_equations
