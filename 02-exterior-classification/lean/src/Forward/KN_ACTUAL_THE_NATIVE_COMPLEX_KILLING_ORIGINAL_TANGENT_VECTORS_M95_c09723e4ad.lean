import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_COMPLEX_KILLING_FIELD_IN_EVERY_HODGE_POSITIVE_SOURCE_BOX_IS_THE_PULLBACK_OF_ONE_PAIR_OF_GENUINE_ORIGINAL_SPACETIME_TENSORS_INCLUDING_THEIR_TWIST_M91
import TOD2_FORWARD_KN_ACTUAL_THE_ZERO_FIRST_ROTATED_FIELD_FIXES_THE_ORIGINAL_FULL_COMPLEX_MAXWELL_TWO_FORM_TO_MINUS_ONE_HALF_BETA_TIMES_THE_ACTUAL_C_HF10D5D92AC_M93
import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_AFFINE_ROOM_HAS_SURJECTIVE_PHYSICAL_DERIVATIVE_ON_EVERY_POINT_AND_ITS_FOUR_BY_FOUR_ZERO_MAXWELL_VALUES_ARE_THE_TRUE_ZERO_FIELD_ON_ALL_TANGENTS_M92
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_MARKED_ORIGINAL_BOX_GIVES_THE_TRUE_DYONIC_MAXWELL_INVERSE_AND_THE_ZERO_CHARGE_VACUUM_LIMIT_WITH_NO_DIVISION_BY_CHARGE_OR_BY_THE_OLD_KILLING_NORM_M91
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_true_complex_two_form_values_on_one_marked_affine_room_own_both_physical_tangent_fiber_equalities_from_a_single_real_multiplier
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (P:ActualAffinePhysicalBox H p)
    (E₀ B₀ K₀ K₁:MetricField M) (a:ℝ) (y:E) (hy:y∈P.dom):
    let s:=fun z=>(P.read z).val
    actualRecoveryNativeOriginalComplexTensor s E₀ B₀ y=scaleForm (a:ℂ) (actualRecoveryNativeOriginalComplexTensor s K₀ K₁ y) →
    E₀ (s y)=a • K₀ (s y) ∧ B₀ (s y)=a • K₁ (s y):=by
  intro s pair
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  have take (F K:MetricField M) (r:∀i j,restMassActualNativeSpacetimeTensorPull s F y i j=a*restMassActualNativeSpacetimeTensorPull s K y i j):
      F (s y)=a • K (s y):=by
    let err:MetricField M:=fun x=>F x-a • K x
    have ze:P.pullOriginal err y=0:=by
      rw [kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P err y hy]
      ext i j
      change F (s y) (L (eAxis i)) (L (eAxis j))-a*K (s y) (L (eAxis i)) (L (eAxis j))=0
      exact sub_eq_zero.mpr (r i j)
    exact sub_eq_zero.mp (kn_actual_one_original_spacetime_affine_box_measurement_of_all_zero_components_of_any_genuine_tensor_is_vanishing_on_the_entire_original_tangent_fiber_with_no_rank_registration P err y hy ze)
  have val(i j:Ix4):Complex.mk (restMassActualNativeSpacetimeTensorPull s E₀ y i j) (restMassActualNativeSpacetimeTensorPull s B₀ y i j)=
      (a:ℂ)*Complex.mk (restMassActualNativeSpacetimeTensorPull s K₀ y i j) (restMassActualNativeSpacetimeTensorPull s K₁ y i j):=congrFun (congrFun pair i) j
  refine ⟨take E₀ K₀ (fun i j=>?_ ),take B₀ K₁ (fun i j=>?_)⟩
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re (val i j)
  · simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using congrArg Complex.im (val i j)

theorem kn_actual_in_every_charged_original_box_the_phased_physical_Maxwell_form_and_its_actual_Hodge_are_the_same_real_multiple_of_the_genuine_Killing_correction_and_twist_on_all_tangent_vectors
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (θ β:ℝ):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun x=>α*D.electric x
    let b:=fun x=>α*D.magnetic x
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let W₀:=actualOrientedDual D.orientation H.g E₀
    (∀x∈H.outside,0<1+H.g x (α • H.T x) (α • H.T x)) →
    (∀x∈H.outside,c*knActualOriginalCoulombPotentialAt H D x=(β:ℂ)*((1-knActualRawPhysicalMarkedErnst H D x)/2)) →
    ∀(p:H'.outside) (P:ActualAffinePhysicalBox H' p),
    (∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) →
    knActualMarkedBoxReadsItsOwnPhysicalSpinCost H D θ P →
    ∀y∈P.dom,E₀ (P.read y).val=(-(β/2)) • knActualPhysicalCorrectedRealTwo H' o a b (P.read y).val ∧
      W₀ (P.read y).val=(-(β/2)) • actualCorrectedTwistTwo H' o a b (P.read y).val:=by
  intro α H' reg o a b c E₀ W₀ gap id p P proper spin y hy
  let s:=fun z=>(P.read z).val
  let Er:=knActualRawPhysicalMarkedErnst H D∘s
  let U:=originalU Er
  let Φ:=fun z=>c*P.originalPhi a b z
  let F:=actualRecoveryNativeOriginalComplexTensor s E₀ W₀
  let K:=P.originalCorrected a b
  let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U (Real.pi/2))
  obtain ⟨_,box⟩:=kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ p P proper
  have safe(z:E) (hz:z∈P.dom):0<1+P.metric z 0 0:=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P z hz]
    exact gap (s z) (reg ▸ (P.read z).property)
  obtain ⟨erased,un,_⟩:=kn_actual_one_source_spin_measurement_on_the_true_horizontal_section_forces_the_entire_complex_first_transformed_field_and_the_full_original_charge_to_Ernst_ratio_differential_to_vanish_on_its_whole_four_dimensional_room P.dom P.metric Er Φ F K box safe 1 (Or.inl rfl) spin y hy
  have eq:Φ y=(β:ℂ)*U y:=id (s y) (reg ▸ (P.read y).property)
  have clock:(∑i,stationTime i*w (Real.pi/2) y i)=1-registeredAngleD U (Real.pi/2) y:=by simp [w,stationTime,actualRecoveryNativeGaugeFromOldMetric]
  have raw:=kn_actual_the_full_original_complex_Maxwell_form_is_the_signed_physical_charge_multiple_of_the_same_corrected_Killing_form_from_the_vanishing_first_field_pointwise_at_every_nonzero_Ernst_denominator U Φ F K w y (β:ℂ) un eq clock erased
  have price: -((β:ℂ)/2)=((-(β/2):ℝ):ℂ):=by push_cast; rfl
  rw [price,show K y=_ from kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns P o proper a b y hy] at raw
  exact kn_actual_true_complex_two_form_values_on_one_marked_affine_room_own_both_physical_tangent_fiber_equalities_from_a_single_real_multiplier P E₀ W₀ _ _ (-(β/2)) y hy raw
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_in_every_charged_original_box_the_phased_physical_Maxwell_form_and_its_actual_Hodge_are_the_same_real_multiple_of_the_genuine_Killing_correction_and_twist_on_all_tangent_vectors
