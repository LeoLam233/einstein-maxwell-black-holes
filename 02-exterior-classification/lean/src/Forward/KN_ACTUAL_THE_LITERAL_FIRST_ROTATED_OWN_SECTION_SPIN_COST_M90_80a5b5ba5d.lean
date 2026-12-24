import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_GAUSS_FRAME_ON_THE_ROTATING_BRANCH_ERASES_THE_ENTIRE_FIRST_COMPLEX_FIELD_AND_GIVES_THE_SINGLE_SECOND_FIELD_EINSTEIN_MAXWELL_SYSTEM_BEFORE_ANY_POLAR_PARAMETERS_M44
import TOD2_FORWARD_KN_ACTUAL_ONLY_THE_ORIGINAL_ZERO_SECTION_SPIN_BUDGET_IS_NEEDED_TO_PRODUCE_EVERY_TRANSFORMED_MAXWELL_GAUSS_READING_IN_THE_NATIVE_FOUR_DIMENSIONAL_STATIONARY_ROOM_M83
import integration_tod3.RecoveryActualOriginalBetaFromPhysicalChartAndOuterMonopole
import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_source_spin_measurement_on_the_true_horizontal_section_forces_the_entire_complex_first_transformed_field_and_the_full_original_charge_to_Ernst_ratio_differential_to_vanish_on_its_whole_four_dimensional_room
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F Hc:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F Hc)
    (safe:∀z∈Ω,0<1+g z 0 0) (sg:ℝ) (sign:sg=1∨sg= -1)
    (zero:knActualZeroSpinOnTheGenuineHorizontalSlice Ω g Er Φ F Hc sg):
    let U:=originalU Er
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
    let W:=fun _:ℝ=>w
    let A:=registeredAngleFirst U Φ F Hc W (Real.pi/2)
    let Z:=fun z=>Φ z/U z
    ∀z∈Ω,A z=0 ∧ U z≠0 ∧ HasFDerivAt Z (0:E→L[ℝ]ℂ) z:=by
  intro U w W A Z
  let G:=registeredAngleMetric g U W (Real.pi/2)
  let B:=registeredAngleSecond U Hc W (Real.pi/2)
  let C:=actualRecoveryPrescribedNativeSpatialCurvature w U Hc
  let V₂:=knActualOriginalReducedSecondPotential Er
  have gauss:=kn_actual_the_genuine_original_four_dimensional_rotation_chart_and_its_one_spatial_zero_spin_measurement_give_the_full_registered_Gauss_book_everywhere_in_that_same_chart Ω g Er Φ F Hc P safe sg zero
  let b:=fun z=>(V₂ z).im
  have round(x:E) (hx:x∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) C sg (b x) x:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) C sg Z V₂ x (gauss x hx)).1
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F Hc P b safe sg sign round
  intro z hz
  have erased: A z=0:=(kn_actual_the_original_physical_Gauss_frame_gives_the_single_electrovac_tensor_system_and_the_entire_first_field_zero_without_any_radial_registration Ω g Er Φ F Hc P b safe sg sign round z hz).1
  have un:U z≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F Hc P z hz (safe z hz)
  obtain ⟨phys,_,_,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F Hc P w ws (fun z _=>wt z) wc z hz un
  have h:=phys.2.1
  change iTwo (realToComplexSlot stationTime) (A z)=chartPotentialOne (fun y=>Φ y/chiAngle (U y) (Real.pi/2)) z at h
  simp only [KNConverse.kn_sZero_actual_angle_uses_U,erased] at h
  have axes:chartPotentialOne Z z=0:=by rw [←h];ext i;simp [iTwo]
  have ud:DifferentiableAt ℝ U z:=by
    have ed: DifferentiableAt ℝ Er z:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hz)).differentiableAt (by simp)
    change DifferentiableAt ℝ (fun k=>(1-Er k)/2) z;fun_prop
  have ph:DifferentiableAt ℝ Φ z:=(P.phiSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have zd:DifferentiableAt ℝ Z z:=by
    change DifferentiableAt ℝ (fun t=>Φ t/U t) z
    simp only [div_eq_mul_inv]
    change DifferentiableAt ℝ (Φ*U⁻¹) z
    exact ph.mul (ud.inv un)
  have each(i:Ix4):fderiv ℝ Z z (eAxis i)=0:=congrFun axes i
  have gz:fderiv ℝ Z z=0:=by
    apply ContinuousLinearMap.ext
    intro v
    have hsum:=congrArg (fderiv ℝ Z z) (sum_smul_eAxis v)
    rw [map_sum] at hsum
    simp only [map_smul,each,smul_zero,Finset.sum_const_zero] at hsum
    exact hsum.symm
  exact ⟨erased,un,gz ▸ zd.hasFDerivAt⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_source_spin_measurement_on_the_true_horizontal_section_forces_the_entire_complex_first_transformed_field_and_the_full_original_charge_to_Ernst_ratio_differential_to_vanish_on_its_whole_four_dimensional_room
