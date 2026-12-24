import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_NATIVE_SECTION_SUPPLIES_THE_SPIN_FRAME_ROTATION_HALF_EXTERIOR_AND_BOTH_MAXWELL_ROWS_BEFORE_DETERMINING_ANY_MODEL_PARAMETER_M52
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_GENUINE_ER_NST_CONSTANTS_FIX_THE_TRUE_PHYSICAL_SPIN_FRAME_ROTATION_NORM_AND_FORCE_BOTH_SHIFT_AND_B_TO_VANISH_IN_THE_ZERO_CASE_M51
import integration_tod3.RecoveryActualRotatingBochnerInOriginalChart
import integration_tod3.SpinActualNativeOpenParallelFlatness

/-! The genuinely rotating positive-C0 branch: with the actual
improved parallel limit, the measured original electromagnetic data,
and inner anchoring of X(u), the true covariant Hessian vanishes.
No separately postulated Killing, flatness, Hodge or Bochner row. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8300000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_positive_rotation_constant_in_a_genuine_fully_measured_native_window_and_its_same_parallel_spin_force_the_whole_original_electric_Hessian_to_vanish
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t β d:ℝ) (z:SpaceModel→Spin):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun y:E=> -(knActualOriginalReducedSecondPotential Er y).re
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let _b:=fun z:SpaceModel=>(V₂ (σ z)).im
    let _ξ:=fun (z:SpaceModel) (i:Ix3)=>G (σ z) 0 i.succ
    let S:=σ ⁻¹' Ω
    let c:=1-β^2-d^2
    (∀y∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ y) →
    (∀y∈S,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
    (∀y∈S,0<p (σ y)+N y) →
    (∀y∈S,Complex.normSq (V₁ (σ y))=β^2 ∧ p (σ y)^2-N y^2=d^2) →
    (∀y∈S,actualRecoveryAxialElectricRead u X y=0) → c≠0 →
    (∀i,ContDiffOn ℝ ∞ (fun y=>z y i) S) →
    (∀y∈S,0<sqSpin (z y)) →
    (∀y∈S,∀i,actualNativeSpinImprovedCov h u i z y=0) →
    ∀q∈S,actualRecoveryCovariantHessian h u q=0:=by
  intro U D w W G A B p σ h N Ω₀ X u V₁ V₂ b ξ S c cost pos plus parms tangent cn zs zp par
  obtain ⟨op,_,us,_,hs,qs,sy,_⟩:=kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω g Er Φ F H P safe t pos plus
  have pay (q:SpaceModel) (hq:q∈S):=kn_actual_one_original_paired_source_measures_the_unchanged_rotation_half_exterior_in_its_true_spatial_triad_together_with_both_Maxwell_rows_and_full_Killing Ω g Er Φ F H P safe s sgn t q cost hq
    ((op.eventually_mem hq).mono (fun y hy=>⟨pos y hy,(plus y hy).ne'⟩))
  obtain ⟨_,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sym (y:E):(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  have eT (y:SpaceModel) (hy:y∈S):∑k:Ix3,actualRecoveryGradient h u y k*ξ y k=0:=by
    have lo:ξ y=h y *ᵥ X y:=funext fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G (σ y) (conn _ hy) (lor _ hy) (sym _) (pos y hy) i
    rw [lo]
    exact (actual_recovery_lowered_true_shift_raised_du_pair (h y) (actualRecoveryLogDifferentialAxis u y) (X y) (sy y hy) (pos y hy)).trans (tangent y hy)
  have sc (y:SpaceModel) (hy:y∈S):b y^2+sq3 ((actualSpinFrame (h y)).transpose *ᵥ ξ y)=c:=
    (kn_actual_the_original_scalar_constants_fix_the_same_triad_rotation_length_and_in_the_zero_case_annihilate_the_genuine_spatial_shift_and_imaginary_potential Ω g Er Φ F H P safe (σ y) hy β d (pos y hy) (parms y hy).1 (parms y hy).2).1
  intro q hq
  obtain ⟨r,eq⟩:=actual_recovery_same_rotating_fields_force_same_electric_locally_constant S op h u b ξ z hs us sy pos qs zs zp par
    (fun y hy=>(pay y hy).2.2.1) eT (fun y hy=>(pay y hy).2.2.2) c cn sc q hq
  have zn:z q≠0:=by
    intro eq0
    have zz:=zp q hq
    rw [eq0] at zz
    simp [sqSpin,hRe] at zz
  have flat (i j:Ix3):actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j q=0:=
    actual_native_open_improved_parallel_gives_same_conformal_flat S op h u hs us sy pos q hq z zs par zn i j
  exact actual_recovery_original_chart_parallel_electric_from_same_local_constant_length S op h u hs us sy pos q hq flat (fun y hy=>(pay y hy).1) r eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_positive_rotation_constant_in_a_genuine_fully_measured_native_window_and_its_same_parallel_spin_force_the_whole_original_electric_Hessian_to_vanish
