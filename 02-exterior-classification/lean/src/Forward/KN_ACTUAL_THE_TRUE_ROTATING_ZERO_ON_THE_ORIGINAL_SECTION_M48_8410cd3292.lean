import TOD2_FORWARD_KN_ACTUAL_THE_SPACELIKE_MINOR_AT_ONE_POINT_OPENS_A_TRUE_AMBIENT_GERM_OF_SMOOTH_LAPSE_FUTURE_UNIT_NORMAL_AND_ITS_EXACT_FULL_COVECTOR_LOWERING_M45
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_ZERO_SECOND_FORM_AND_ORIGINAL_KILLING_FLOW_IDENTIFY_EACH_LAPSE_DERIVATIVE_WITH_THE_NORMAL_TIME_EXTERIOR_COMPONENT_NO_HORIZONTAL_FIELD_INPUT_M46
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PURE_SECOND_FIELD_AT_ZERO_SPIN_COST_HAS_ZERO_DUAL_NORMAL_CONTRACTION_IN_ALL_COORDINATE_DIRECTIONS_AND_AN_ELECTRIC_NORMAL_ROW_DP_OVER_N_M46
import TOD2_FORWARD_KN_ACTUAL_TRUE_KILLING_COVECTOR_PAIRED_WITH_THE_SOLE_ORIGINAL_SECOND_MAXWELL_AND_ITS_ACTUAL_ERNST_POTENTIAL_M45
import TOD2_FORWARD_KN_ACTUAL_THE_REGULAR_ORIGINAL_ERNST_WINDOW_MAKES_ALL_COMPONENTS_OF_ITS_CANONICAL_NATIVE_RANK_METRIC_STATIONARY_WITHOUT_A_NEW_KILLING_HYPOTHESIS_M43
import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_FULLY_MEASURED_PAIRED_FRAME_TIES_BOTH_ERNST_SCALARS_THE_GENUINE_SHIFT_AND_THE_ENTIRE_NATIVE_SECOND_FUNDAMENTAL_FORM_TO_ITS_ZERO_COST_M42

/-! Before selecting u, d or a polar chart, the same physical frame
supplies K=0, the true Killing exterior and the two contractions along n.
Multiplying its genuine lapse derivative by N gives p dp on the true
source section, hence the measured mass gap is locally constant. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_real_linear_Killing_exterior_pairing_pulls_unchanged_onto_two_true_test_velocities
    (W F B:FourMatrix) (a b:ℝ) (v n:Ix4→ℝ) (eq:∀i j,W i j=2*(a*F i j+b*B i j)):
    frameTwoEval W v n=2*(a*frameTwoEval F v n+b*frameTwoEval B v n) := by
  simp only [frameTwoEval_read]
  simp only [Finset.mul_sum,mul_add]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [eq i j]
  ring

theorem kn_actual_on_any_regular_spacelike_original_rotating_section_the_real_single_spin_cost_forces_N_times_dN_to_equal_p_times_dp_before_fixing_its_constant_or_sign
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let p:=fun z=> -(V₂ z).re
    let N:=restMassTrueGraphLapse G
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z) →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
      ∀i:Ix3,N y*chartPartial N y i.succ=p y*chartPartial p y i.succ := by
  intro U D w W G A B Ω₀ V₁ V₂ p N cost pos i
  let n:=restMassTrueGraphNormal G
  let Y:=fun _:E=>eAxis 0
  let C:=writtenKillingTwo G Y
  have raw (x:E) (hx:x∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ x).im x ∧ knActualNativeOriginalSliceCoordinateShape G x=0:=
    kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ x (cost x hx)
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy:(G y).transpose=G y:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) y
  have hd:0<(restMassPhysicalSpatialBlock G y).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (conn y hy) (lor y hy) sy pos).1
  obtain ⟨nd,_,n0,np,norm⟩:=kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ G Ω P.ernst.isOpen gs lor conn y hy hd
  have zero (j:Ix3):christoffel G y 0 i.succ j.succ=0:=by
    have r:=congrFun (congrFun (raw y hy).2 i) j
    change N y*christoffel G y 0 i.succ j.succ=0 at r
    exact (mul_eq_zero.mp r).resolve_left np.ne'
  have stat:=(kn_actual_every_coefficient_of_the_true_canonical_rotating_metric_is_stationary_on_the_same_original_chart Ω g Er Φ F H P safe).1
  have dn:=kn_actual_the_stationary_native_lapse_derivative_is_minus_half_the_true_Killing_exterior_on_its_original_normal_when_its_spatial_shape_vanishes G Ω P.ernst.isOpen y hy (conn y hy) stat i (nd.differentiableAt (by simp)) n0.ne' norm zero
  have read:=kn_actual_the_true_Killing_exterior_in_the_original_rotating_source_is_twice_the_actual_second_potential_paired_with_the_closed_second_Maxwell_field Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn (fun z hz=>(raw z hz).1) y hy
  have fr:=kn_actual_the_measured_rotating_source_gives_dp_over_lapse_and_zero_magnetic_contraction_on_its_own_unit_normal_before_identifying_the_mass_gap Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn (fun z hz=>(raw z hz).1) y hy
  have rr:=kn_actual_a_real_linear_Killing_exterior_pairing_pulls_unchanged_onto_two_true_test_velocities (C y) (readRealTwo B y) (readImagTwo B y) (V₂ y).re (V₂ y).im (frameUnit i.succ) (n y).ofLp read
  have ax:WithLp.toLp 2 (frameUnit i.succ)=eAxis i.succ:=by
    apply PiLp.ext
    intro k
    simp [frameUnit,eAxis,Pi.single_apply]
  rw [kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors,ax] at rr
  change chartB C y (eAxis i.succ) (n y)=2*((V₂ y).re*frameTwoEval (readRealTwo B y) (frameUnit i.succ) (n y).ofLp+
    (V₂ y).im*frameTwoEval (readImagTwo B y) (frameUnit i.succ) (n y).ofLp) at rr
  rw [fr.1,fr.2,mul_zero,add_zero] at rr
  change chartPartial N y i.succ= -chartB C y (eAxis i.succ) (n y)/2 at dn
  rw [rr] at dn
  change N y*chartPartial N y i.succ= -(V₂ y).re*chartPartial p y i.succ
  rw [dn]
  change N y*(-(2*((V₂ y).re*(chartPartial p y i.succ/N y)))/2)= -(V₂ y).re*chartPartial p y i.succ
  have nz:N y≠0:=np.ne'
  field_simp [nz]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_any_regular_spacelike_original_rotating_section_the_real_single_spin_cost_forces_N_times_dN_to_equal_p_times_dp_before_fixing_its_constant_or_sign
