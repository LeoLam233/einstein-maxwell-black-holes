import integration_tod3.RecoveryActualTrueNormalElectricAndThreeScalarDerivativeRowsDetermineEveryOriginalSliceSlot
import integration_tod3.RecoveryActualTrueProductFromSamePairedRotation
import TOD2_REALIZATION_KN_S0_ACTUAL_PRODUCT_ELECTRIC_STRESS_R2

/-! This is a calculation on the genuine chart with base variables
(t,r,theta,phi), not formal differentiation of latitude coefficients.
Zero improved-spin defect and three original normal contractions
yield the actual signed dr wedge dt and its complex dual partner. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryTransform StationaryRicci SpinClifford SpinEnd PairedGeometry
  RestHarmonic EMClassification.PairedFlux KNConverse ChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
local notation "E" => SpaceTimeModel

theorem kn_actual_three_genuine_radial_normal_E_slots_and_the_same_true_wedge_yield_the_full_oriented_seed
    (F:Cov2) (x:E) (N:ℝ) (E₂:(Ix4→ℝ)→ℝ)
    (electric:∀v w,frameTwoEval (F x) v w= -N*(v 0*E₂ w-w 0*E₂ v))
    (rad:∀i:Ix3,axisRead 1 (eAxis i.succ)=N*E₂ (frameUnit i.succ)):
    F x=actualKNSeedElectricTwo := by
  ext i j
  have t:=actual_recovery_three_actual_electric_gradient_axes_identify_the_entire_native_Maxwell_wedge
    F x N E₂ (axisRead 1) electric rad (eAxis i) (eAxis j)
  rw [chartB_axes] at t
  rw [t]
  fin_cases i <;> fin_cases j <;> norm_num [eAxis,axisRead,actualKNSeedElectricTwo]

theorem kn_actual_original_spin_cost_and_radial_law_on_the_real_normalized_polar_chart_give_both_true_selfdual_forms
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
    MetricConnectionAt G x →
    (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) v) →
    (∀J:FourMatrix,ηLorentzFour=J.transpose*G x*J→0<s*J.det→J *ᵥ frameUnit 0=n.ofLp→
      ∃S:ActualPairSlot,defectQuadratic S=0 ∧
      (∀i:Ix3,S.E₁ i= -((J.transpose*readRealTwo A x*J) 0 i.succ)) ∧
      (∀i:Ix3,S.B₁ i= -((J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ)) ∧
      (∀i:Ix3,S.magnetic i= -((J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ))) →
    (∀i:Ix3,axisRead 1 (eAxis i.succ)=N*E₂ (frameUnit i.succ)) →
    A x=0 ∧ readRealTwo A x=0 ∧ readRealTwo B x=actualKNSeedElectricTwo ∧
      IsWrittenSelfDual G A x ∧ IsWrittenSelfDual G B x ∧
      (∀i j,ricci G x i j=2*emStress G (readRealTwo B) x i j) := by
  intro U W G A B N n E₂ conn pos cost rad
  obtain ⟨_,J,gj,js,jn,read⟩:=actual_recovery_registered_equality_cost_yields_same_trueproduct_and_inverse
    Ω g Epot Φ F H P w wSm wT wC x hx un s sgn conn pos
  obtain ⟨S,zero,e₁,b₁,b₂⟩:=cost J gj js jn
  obtain ⟨az,elec,ein,_,_⟩:=read S zero e₁ b₁ b₂
  obtain ⟨_,hd₁,hd₂,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals
    Ω g Epot Φ F H P w wSm wT wC x hx un
  change A x=0 at az
  have ar:readRealTwo A x=0:=by ext i j;change (A x i j).re=0;rw [az];rfl
  exact ⟨az,ar,kn_actual_three_genuine_radial_normal_E_slots_and_the_same_true_wedge_yield_the_full_oriented_seed
    (readRealTwo B) x N E₂ elec rad,hd₁,hd₂,ein⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_spin_cost_and_radial_law_on_the_real_normalized_polar_chart_give_both_true_selfdual_forms
