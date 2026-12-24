import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_GAUSS_WINDOW_SUPPLIES_BOTH_NATIVE_MAXWELL_ROWS_HARMONIC_ELECTRIC_POTENTIAL_AND_ORIENTED_MAGNETIC_CARTAN_ROW_ON_THE_SAME_GERM_M42
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACELIKE_SECTION_GIVES_SMOOTH_LAPSE_AND_BOTH_TRUE_ERNST_SCALARS_AND_THE_GENUINE_RAISED_SHIFT_BEFORE_CARTAN_M43

/-! The Cartan axial scalar uses the actual mixed old-source metric row.
Its derivative vanishes in every rotating original chart without any
separate electric density, magnetic gradient, lapse regularity or
choice of an axial coordinate. Remaining geometric input here is the
Killing jet of that same measured covector. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_native_axial_Maxwell_scalar_has_zero_derivative_from_the_same_original_Gauss_cost_without_a_separate_harmonic_or_magnetic_premise
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t d:ℝ) (q:SpaceModel):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
    let _ψ:=fun z:SpaceModel=>(knActualOriginalReducedSecondPotential Er (σ z)).im
    let S:=σ ⁻¹' Ω
    let ξ:=fun (z:SpaceModel) (i:Ix3)=>G (σ z) 0 i.succ
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
    σ q∈Ω →
    (∀z∈S,(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) ∧ 0<p (σ z)+N z ∧
      (p (σ z))^2-(N z)^2=d^2) →
    actualRecoveryCovectorJet h ξ q+(actualRecoveryCovectorJet h ξ q).transpose=0 →
    HasFDerivAt (actualRecoveryAxialElectricRead u X) (0:SpaceModel→L[ℝ]ℝ) q := by
  intro U D w W G A B p σ h N Ω₀ X u ψ S ξ cost hq old kill
  obtain ⟨op,ns,us,bs,hs,ps,sy,raise⟩:=kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω g Er Φ F H P safe t (fun z hz=>(old z hz).1) (fun z hz=>(old z hz).2.1)
  have smoothN (z:SpaceModel) (hz:z∈S):DifferentiableAt ℝ N z:=(ns.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨harm,db⟩:=kn_actual_one_original_rotating_Gauss_window_supplies_both_native_Maxwell_equations_on_its_own_electric_logarithm_and_signed_imaginary_Ernst_part Ω g Er Φ F H P b safe s sgn t d q cost hq
    (fun z hz=>⟨(old z hz).1,(old z hz).2.1,(old z hz).2.2,smoothN z hz⟩)
  have mx:actualRecoveryLogDifferentialAxis ψ=ᶠ[𝓝 q](fun z=>(1*actualHorizontalChartDensity h z) •
      cross3 (actualRecoveryGradient h u z) (actualNativeRaiseCovector h ξ z)):=by
    filter_upwards [db,op.eventually_mem hq] with z hz hs'
    have ee:actualNativeRaiseCovector h ξ z=X z:=raise hs'
    change actualRecoveryLogDifferentialAxis ψ z=(1*actualHorizontalChartDensity h z) • cross3 (actualRecoveryGradient h u z) (actualNativeRaiseCovector h ξ z)
    rw [one_mul,ee]
    exact hz
  have hz:=actual_recovery_rotating_same_physical_axial_electric_has_zero_original_derivative
    S op h ξ u ψ 1 one_ne_zero hs us bs ps sy (fun z hz=>(old z hz).1) q hq kill harm mx
  apply hz.congr_of_eventuallyEq
  filter_upwards [op.eventually_mem hq] with z hz
  unfold actualRecoveryAxialElectricRead
  rw [raise hz]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_native_axial_Maxwell_scalar_has_zero_derivative_from_the_same_original_Gauss_cost_without_a_separate_harmonic_or_magnetic_premise
