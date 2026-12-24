import TOD2_FORWARD_KN_ACTUAL_THE_NONEXTREME_STATIC_ORIGINAL_SPATIAL_EINSTEIN_EQUATION_FORCES_THE_ENTIRE_COVARIANT_HESSIAN_IN_ARBITRARY_SOURCE_COORDINATES_M54
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_POSITIVE_GLOBAL_GAP_ON_AN_OPEN_NATIVE_ROOM_DETERMINES_THE_FULL_VECTOR_DERIVATIVE_OF_BOTH_SCALARS_AND_SMOOTHNESS_OF_THE_SECOND_POTENTIAL_M55
import TOD2_FORWARD_KN_ACTUAL_ZERO_ROTATION_PRICE_PROMOTES_THE_REAL_NATIVE_STATIC_ADM_METRIC_TO_AN_ENTIRE_ORIGINAL_OPEN_SPACETIME_GERM_AND_PRESERVES_THE_SINGLE_FIELD_EINSTEIN_EQUATION_M52
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_GENUINE_ER_NST_CONSTANTS_FIX_THE_TRUE_PHYSICAL_SPIN_FRAME_ROTATION_NORM_AND_FORCE_BOTH_SHIFT_AND_B_TO_VANISH_IN_THE_ZERO_CASE_M51
import integration_tod3.SpinActualNativeOpenParallelFlatness
import TOD2_FORWARD_KN_ACTUAL_POSITIVE_ROTATION_CONSTANT_ON_THE_GENUINE_SOURCE_FORCES_THE_FULL_COVARIANT_ELECTRIC_HESSIAN_TO_VANISH_WITHOUT_A_SEPARATE_BOCHNER_OR_ROTATION_FIELD_M55

/-! The C₀=0, d>0 alternative on the genuine physical equality
chart. The original determinant balance gives X=0; native Maxwell
supplies harmonicity and the negative wedge; actual improved spin
gives conformal flatness. No Einstein, flat, harmonic, scalar-row,
normal-chart, or independent-coordinate registration premise. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_nonextreme_static_branch_in_any_true_Gauss_chart_forces_parallel_electric_field_from_its_own_improved_spin_and_the_same_measured_primitive
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t β d:ℝ) (spin:SpaceModel→Spin):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let p:=fun z:SpaceModel=> -(V₂ (σ z)).re
    let u:=fun z:SpaceModel=>Real.log (p z+N z)
    let S:=σ ⁻¹' Ω
    (∀y∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ y) →
    (∀y∈S,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
    (∀y∈S,0<p y) →
    (∀y∈S,Complex.normSq (V₁ (σ y))=β^2 ∧ p y^2-N y^2=d^2) →
    1-β^2-d^2=0 → 0<d →
    (∀i,ContDiffOn ℝ ∞ (fun y=>spin y i) S) → (∀y∈S,0<sqSpin (spin y)) →
    (∀y∈S,∀i,actualNativeSpinImprovedCov h u i spin y=0) →
    ∀q∈S,actualRecoveryCovariantHessian h u q=0:=by
  intro U D w W G A B σ h N Ω₀ V₁ V₂ p u S cost pos pp parms zero dd ss sp par
  have raw (y:E) (hy:y∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ y).im y:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ y (cost y hy)).1
  have np (x:SpaceModel) (hx:x∈S):0<N x:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hN,_,_,_,_,_,_⟩:=raw (σ x) hx
    exact hN
  have plus (x:SpaceModel) (hx:x∈S):0<p x+N x:=add_pos (pp x hx) (np x hx)
  obtain ⟨op,ns,us,_,hs,_,sy,_⟩:=kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω g Er Φ F H P safe t pos plus
  obtain ⟨ps,grad⟩:=kn_actual_two_native_smooth_lapse_log_reads_and_the_same_constant_gap_recover_the_entire_coordinate_free_gradient_and_original_scalar_smoothness S op p N d plus (fun x hx=>(parms x hx).2) ns us
  have pay (x:SpaceModel) (hx:x∈S):=kn_actual_both_original_native_Maxwell_equations_are_local_consequences_of_one_fully_measured_spacelike_window_before_either_end_is_known Ω g Er Φ F H P safe s sgn t x cost hx ((op.eventually_mem hx).mono (fun y hy=>⟨pos y hy,(plus y hy).ne'⟩))
  have price (x:SpaceModel) (hx:x∈S):endMatrixPair (h x) (actualRecoveryTrueProductShift G (σ x)) (actualRecoveryTrueProductShift G (σ x))=0:=by
    have off:actualRecoveryTrueProductShift G (σ x)=0:=
      ((kn_actual_the_original_scalar_constants_fix_the_same_triad_rotation_length_and_in_the_zero_case_annihilate_the_genuine_spatial_shift_and_imaginary_potential Ω g Er Φ F H P safe (σ x) hx β d (pos x hx) (parms x hx).1 (parms x hx).2).2.2 zero).2
    rw [off];simp [endMatrixPair]
  let V:=Ω∩(σ∘actualRecoveryProductSpace)⁻¹' Ω
  obtain ⟨vo,metric,_⟩:=kn_actual_the_zero_true_shift_price_from_one_original_physical_section_gives_the_full_four_dimensional_static_metric_germ_and_its_true_electrovac_system Ω g Er Φ F H P (fun y=>(V₂ y).im) safe s sgn t raw (fun y hy=>⟨pos y hy,price y hy⟩)
  obtain ⟨gs,lor,_⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sym (y:E):(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  intro q hq
  have zz:spin q≠0:=by
    intro e
    have z:=sp q hq
    rw [e] at z
    simp [sqSpin,hRe] at z
  have flat (i j:Ix3):actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j q=0:=
    actual_native_open_improved_parallel_gives_same_conformal_flat S op h u hs us sy pos q hq spin ss par zz i j
  have reg:=(pay q hq).2.2.self_of_nhds
  have projection:actualRecoveryProductSpace (σ q)=q:=by
    apply PiLp.ext;intro i;exact (rest_time_written_slice_reads t q i).2
  have vq:σ q∈V:=⟨hq,by change σ (actualRecoveryProductSpace (σ q))∈Ω;rw [projection];exact hq⟩
  exact kn_actual_the_static_nonextreme_Einstein_equation_on_an_actual_open_native_four_dimensional_room_forces_the_electric_Hessian_to_vanish_in_arbitrary_coordinates S op h p N u hs ps ns us sy pos np q hq d dd (pp q hq) (parms q hq).2 flat (fun x hx=>(pay x hx).1) grad G (readRealTwo B) t V vo vq
    (fun i j=>(gs i j).mono Set.inter_subset_left) sym (fun _ hy=>lor _ hy.1) metric reg.2.2.2.2
    (kn_actual_the_original_physical_Gauss_frame_gives_the_single_electrovac_tensor_system_and_the_entire_first_field_zero_without_any_radial_registration Ω g Er Φ F H P (fun y=>(V₂ y).im) safe s sgn raw (σ q) hq).2.2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_nonextreme_static_branch_in_any_true_Gauss_chart_forces_parallel_electric_field_from_its_own_improved_spin_and_the_same_measured_primitive
