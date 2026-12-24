import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import TOD2_FORWARD_KN_ACTUAL_THE_LITERAL_FIRST_ROTATED_POTENTIAL_HAS_ZERO_FOUR_DIMENSIONAL_DERIVATIVE_AND_VANISHING_FIRST_COMPLEX_FIELD_THROUGHOUT_EACH_TRUE_BOX_FROM_ITS_OWN_SECTION_SPIN_COST_M90
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel

theorem kn_actual_at_any_single_true_source_event_the_two_zero_first_Maxwell_readings_already_erase_the_whole_complex_projective_field_and_the_genuine_four_derivative_of_the_actual_charge_ratio_without_any_other_zero_defect_or_assumed_nearby_window
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K) (x:E) (hx:x∈Ω) (safe:0<1+g x 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let W:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U W t
    let A:=registeredAngleFirst U Φ F K W t
    let Z:=fun z=>Φ z/U z
    ∀J:FourMatrix,ηLorentzFour=J.transpose*G x*J → 0<J.det →
      actualPairElectricWritten (readRealTwo A) x J=0 →
      actualPairMagneticWritten G (readRealTwo A) x J 1=0 →
      A x=0 ∧ U x≠0 ∧ HasFDerivAt Z (0:E→L[ℝ]ℂ) x:=by
  intro U t W G A Z J ortho plus elec magn
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P x hx safe
  obtain ⟨lor,sk,_,dual,_⟩:=kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart Ω g Er Φ F K P x hx un
  have erased:readRealTwo A x=0:=by
    apply actual_recovery_first_zero_from_original_normal_fields (G x) _ J 1 (Or.inl rfl) lor (by simpa only [one_mul] using plus) ortho (fun i j=>congrArg Complex.re (sk i j))
    · intro i
      have v:=congrFun elec i
      exact neg_eq_zero.mp v
    · intro i
      have v:=congrFun magn i
      exact neg_eq_zero.mp v
  have full:A x=0:=actual_recovery_selfdual_real_zero_forces_entire_original_complex_field_zero G A x dual erased
  obtain ⟨V,_,_,_,_,first,_⟩:=kn_actual_the_true_horizontal_gauge_at_each_one_event_is_realized_by_a_genuine_open_room_two_field_Einstein_Maxwell_solution_with_the_same_metric_and_both_fields_at_that_event_and_its_own_true_curvature Ω g Er Φ F K P x hx
  have ch:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un
  have c:=(actual_canonical_Maxwell_read_at Ω g Er Φ F K P V t x hx ch).1.2.2.2
  change iTwo (realToComplexSlot stationTime) (registeredAngleFirst U Φ F K V.angle t x)=chartPotentialOne (fun y=>Φ y/chiAngle (U y) t) x at c
  have fv:registeredAngleFirst U Φ F K V.angle t x=0:=first.trans full
  have chi(y:E):chiAngle (U y) t=U y:=kn_sZero_actual_angle_uses_U (U y)
  have ratio:(fun y=>Φ y/chiAngle (U y) t)=Z:=funext (fun y=>congrArg (fun d:ℂ=>Φ y/d) (chi y))
  rw [fv,ratio] at c
  have axes:chartPotentialOne Z x=0:=by rw [←c];ext i;simp [iTwo]
  have ud:DifferentiableAt ℝ U x:=by
    have ed:DifferentiableAt ℝ Er x:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change DifferentiableAt ℝ (fun k=>(1-Er k)/2) x
    fun_prop
  have ph:DifferentiableAt ℝ Φ x:=(P.phiSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have zd:DifferentiableAt ℝ Z x:=by
    change DifferentiableAt ℝ (fun y=>Φ y/U y) x
    apply (ph.mul (ud.inv un)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun y=>show Φ y/U y=Φ y*(U y)⁻¹ from div_eq_mul_inv _ _)
  have cols(i:Ix4):fderiv ℝ Z x (eAxis i)=0:=congrFun axes i
  have allZ:fderiv ℝ Z x=0:=by
    apply ContinuousLinearMap.ext
    intro v
    have pr:=congrArg (fderiv ℝ Z x) (sum_smul_eAxis v)
    rw [map_sum] at pr
    simp only [map_smul,cols,smul_zero,Finset.sum_const_zero] at pr
    exact pr.symm
  refine ⟨full,un,?_⟩
  rw [←allZ]
  exact zd.hasFDerivAt
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_at_any_single_true_source_event_the_two_zero_first_Maxwell_readings_already_erase_the_whole_complex_projective_field_and_the_genuine_four_derivative_of_the_actual_charge_ratio_without_any_other_zero_defect_or_assumed_nearby_window
