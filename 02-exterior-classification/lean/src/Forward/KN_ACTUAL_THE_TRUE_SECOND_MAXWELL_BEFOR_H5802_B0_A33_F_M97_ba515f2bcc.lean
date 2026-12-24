import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94
import TOD2_FORWARD_KN_ACTUAL_THE_CLOCK_COLUMN_AND_TRUE_SHIFT_OF_THE_NORMAL_TETRAD_EVALUATE_BOTH_REAL_DERIVATIVES_OF_THE_ACTUAL_COMPLEX_STATIONARY_POTENTIAL_IN_EVERY_ORIGINAL_SPATIAL_LEG_M95
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_GENUINE_DIRAC_SLOT_MEASURES_THE_ORIGINAL_TRANSFORMED_SHAPE_BOTH_MAXWELL_FIELDS_AND_SECTION_CURVATURE_WITHOUT_A_HCC23154665_M90
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open EMClassification.PairedFlux SpinEnd SwitchedFlux KNConverse

theorem kn_actual_the_second_true_potential_in_its_original_positive_horizontal_room_has_its_two_intrinsic_three_direction_rows_dp_and_db_from_the_full_Maxwell_and_dual_in_the_preferred_spin_frame_without_any_cost_or_curl_hypothesis
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U w t
    let V:=knActualOriginalReducedSecondPotential Er
    let B:=registeredAngleSecond U K w t
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let N:=restMassTrueGraphLapse G y
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let E₂:=actualPairElectricWritten (readRealTwo B) y J
    let B₂:=actualPairMagneticWritten G (readRealTwo B) y J 1
    (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    ∀i:Ix3,
      let v:=WithLp.toLp 2 (J *ᵥ frameUnit i.succ)
      fderiv ℝ (fun z=> -(V z).re) y v=(N • E₂-cross3 X B₂) i ∧
      fderiv ℝ (fun z=>(V z).im) y v=((-N) • B₂-cross3 X E₂) i:=by
  intro U t w G V B J L N X E₂ B₂ pos
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P y hy (safe y hy)
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F K P safe y hy pos
  obtain ⟨np,plus,gram,sp,normJ,jl⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  let ν:=restMassTrueGraphNormal G y
  have oo:0<1*J.det:=by simpa only [one_mul] using plus
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 oo sp
  have hdet:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1
  obtain ⟨_,_,unit,low⟩:=rest_mass_true_graph_normal_really_future_and_unit G y conn lor hdet
  have q:=rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G) (restMassTrueGraphLapse G) y ν low
  change chartB G y ν ν= -N*ν 0 at q
  rw [unit] at q
  have nu:ν 0=N⁻¹:=by apply (mul_right_inj' np.ne').mp;rw [mul_inv_cancel₀ np.ne'];linarith only [q]
  have j0:J 0 0=N⁻¹:=nu
  have time:J *ᵥ horizontalFrameY N X=frameUnit 0:=kn_actual_the_original_stationary_time_axis_is_the_image_of_the_full_shift_and_lapse_in_every_point_matched_normal_tetrad_with_its_own_spatial_shift J N np ν (actualRecoveryTrueProductShift G y) j0 sp normJ (fun _=>rfl) lu
  obtain ⟨_,_,sk,_,sd⟩:=kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart Ω g Er Φ F K P y hy un
  have skew(i j:Ix4):readRealTwo B y i j= -readRealTwo B y j i:=by simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (sk i j)
  have star:physicalPointDual (G y) (readRealTwo B y) 1=readImagTwo B y:=actual_writtenHodge_as_physicalPoint G B y sd.1
  have full:= (kn_actual_the_prescribed_horizontal_fields_on_the_actual_same_section_immediately_have_both_correct_complex_potential_contractions_in_all_four_original_columns_without_any_assumption_of_zero_twist_or_spin Ω g Er Φ F K P y hy un).2
  have Vval:V=(fun z=> -(1-U z)/U z):=by
    funext z
    change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have formula:V=(fun z=>manuscriptV₂ Er (sinAngle t) z/U z):=by
    funext z;change _/chiAngle (U z) (Real.pi/2)=_;rw [kn_sZero_actual_angle_uses_U]
  have orig:iTwo (realToComplexSlot stationTime) (B y)=chartPotentialOne V y:=by rw [formula];exact full
  have ud:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have const:DifferentiableAt ℝ (fun _:E=>(1:ℂ)) y:=differentiableAt_const _
  have invU:DifferentiableAt ℝ (fun z=>(U z)⁻¹) y:=ud.inv un
  have vd:DifferentiableAt ℝ V y:=by
    rw [Vval]
    apply ((const.sub ud).neg.mul invU).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show -(1-U z)/U z= -(1-U z)*(U z)⁻¹ from div_eq_mul_inv _ _)
  have re:DifferentiableAt ℝ (fun p=>(V p).re) y:=Complex.reCLM.differentiableAt.comp y vd
  intro i v
  have rows:=kn_actual_the_complex_stationary_potential_contraction_in_an_actual_source_chart_gives_both_real_gradient_rows_on_all_original_tangents B V y vd orig v
  have fr:=actualHorizontalPotGrad_in_normal_frame (G y) (readRealTwo B y) J 1 N X (Or.inl rfl) lor oo gram skew i
  change frameTwoEval (readRealTwo B y) (J *ᵥ horizontalFrameY N X) (J *ᵥ frameUnit i.succ)=horizontalElectricDerivative N X E₂ B₂ i ∧ frameTwoEval (physicalPointDual (G y) (readRealTwo B y) 1) (J *ᵥ horizontalFrameY N X) (J *ᵥ frameUnit i.succ)=horizontalMagneticDerivative N X E₂ B₂ i at fr
  rw [time,star] at fr
  have rr:=rows.1.trans fr.1
  have ii:=rows.2.trans fr.2
  refine ⟨?_,ii⟩
  have negRow:fderiv ℝ (fun z=> -(V z).re) y= -fderiv ℝ (fun z=>(V z).re) y:=re.hasFDerivAt.neg.fderiv
  rw [negRow]
  change -(fderiv ℝ (fun z=>(V z).re) y v)=N*E₂ i-cross3 X B₂ i
  change fderiv ℝ (fun z=>(V z).re) y v= -N*E₂ i+cross3 X B₂ i at rr
  linarith only [rr]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_second_true_potential_in_its_original_positive_horizontal_room_has_its_two_intrinsic_three_direction_rows_dp_and_db_from_the_full_Maxwell_and_dual_in_the_preferred_spin_frame_without_any_cost_or_curl_hypothesis
