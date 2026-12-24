import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INPUT_BUILDS_GENUINE_ADM_NORMALIZED_EINSTEIN_MAXWELL_BOXES_FOR_ITS_OWN_MARKED_ERNST_FUNCTION_AND_KILLING_FIELD_WITHOUT_A_POSTULATED_LOCAL_TRANSFORM_M85
import TOD2_FORWARD_KN_ACTUAL_THE_ONE_ORIGINAL_STATIONARY_ELECTROVAC_BOX_IS_PRESERVED_BY_THE_ENTIRE_COMPLEX_DUALITY_PHASE_TOGETHER_WITH_ITS_TRUE_GAUGED_POTENTIAL_AND_UNCHANGED_CORRECTED_KILLING_FORM_M83
import TOD2_FORWARD_KN_ACTUAL_EVERY_REAL_ORIENTED_STATIONARY_SOURCE_BOX_READS_THE_SAME_PHASE_OF_THE_ACTUAL_MAXWELL_FIELD_AND_ITS_GENUINE_PHYSICAL_HODGE_ON_ALL_FOUR_DERIVATIVE_COLUMNS_M83
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_OPEN_SOURCE_REGISTRATION_OF_THE_SAME_NATIVE_FARADAY_TENSOR_TRANSPORTS_ITS_HODGE_CLOSURE_STRESS_AND_CORRECTED_KILLING_ROWS_AS_A_SINGLE_IDENTITY_M84
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (θ:ℝ):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let dom:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion dom D.orientation
    let a:=fun x=>α*D.electric x
    let b:=fun x=>α*D.magnetic x
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    ∀(p:H'.outside) (W:ActualAffinePhysicalBox H' p),
    (∀z∈W.dom,0<o.sign p.val (W.coordinates z)*(actualChartJacobian W.coordinates z).det) →
    let s:=fun z=>(W.read z).val
    (∀z∈W.dom,W.metric z=restMassActualNativeSpacetimeTensorPull s H.g z) ∧
    ActualOriginalRotationChart W.dom W.metric (knActualRawPhysicalMarkedErnst H D ∘ s)
      (fun z=>c*W.originalPhi a b z)
      (actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀))
      (W.originalCorrected a b):=by
  intro α H' dom o a b c E₀ p W ori s
  let ψ:=fun x=>α^2*D.twist x
  obtain ⟨da,db,dp,st⟩:=kn_actual_one_retimed_original_input_and_one_marked_DOC_orientation_supply_both_physical_Maxwell_contractions_the_genuine_twist_contraction_and_all_three_stationary_potentials H D α (inv_pos.mpr D.a0)
  have raw:=W.produces_originalRotationChart o ori a b ψ da db dp (fun y hy t=>(st y hy t).1) (fun y hy t=>(st y hy t).2.1) (fun y hy t=>(st y hy t).2.2)
  have eq:EqOn (knActualRawPhysicalMarkedErnst H D ∘ s) (W.originalErnst a b ψ) W.dom:=by
    intro z hz
    let y:=s z
    have tt:W.metric z 0 0=α^2*H.g y (H.T y) (H.T y):=by
      rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' W z hz]
      change H.g y (α • H.T y) (α • H.T y)=α^2*H.g y (H.T y) (H.T y)
      rw [(H.g y (α • H.T y)).map_smul,(H.g y).map_smul]
      change α*(α*H.g y (H.T y) (H.T y))=_
      ring
    change ((-(α^2*H.g y (H.T y) (H.T y))-(α*D.electric y)^2-(α*D.magnetic y)^2:ℝ):ℂ)+Complex.I*((α^2*D.twist y:ℝ):ℂ)=Complex.mk (-W.metric z 0 0-(α*D.electric y)^2-(α*D.magnetic y)^2) (α^2*D.twist y)
    rw [tt]
    have parts (r i:ℝ):((r:ℂ)+Complex.I*(i:ℂ))=Complex.mk r i:=by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    exact parts _ _
  have pp:=kn_actual_a_registration_of_the_same_original_Ernst_on_its_real_open_box_also_registers_its_full_source_equations_and_its_true_differential _ _ _ _ _ _ _ raw eq
  have phase:=kn_actual_a_constant_unit_electromagnetic_phase_preserves_the_complete_genuine_original_rotation_chart_and_its_Einstein_equation_on_the_oriented_DOC_alone _ _ _ _ _ _ pp (Real.cos θ) (Real.sin θ) (by rw [add_comm,Real.sin_sq_add_cos_sq])
  refine ⟨fun z hz=>kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns W H'.g z hz,?_⟩
  apply kn_actual_identifying_the_whole_Maxwell_tensor_on_the_actual_open_chart_transports_its_closed_self_dual_stress_and_Killing_equations_to_the_identical_native_field _ _ _ _ _ _ _ phase
  intro z hz
  exact (kn_actual_every_complex_phase_has_as_its_two_real_native_fields_the_actual_rotated_Maxwell_tensor_and_the_true_metric_Hodge_of_that_very_tensor W o ori (Real.cos θ) (Real.sin θ) z hz).symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential
