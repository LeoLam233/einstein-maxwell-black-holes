import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_SECOND_FIELD_AND_ITS_COMPANION_ALREADY_FORM_THE_SAME_NATIVE_HODGE_PAIR_OF_THE_FULL_PROJECTIVE_METRIC_ON_EV_HF01D52DE6C_M91
import TOD2_FORWARD_KN_ACTUAL_THE_INTRINSIC_HODGE_DUAL_OF_A_METRIC_LORENTZ_ONLY_IN_THE_TRUE_EXTERIOR_IS_READ_IN_EVERY_GENUINE_POSITIVELY_MARKED_AFFINE_ROOM_WITHOUT_AN_EXTENSION_HYPOTHESIS_M93
import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_AFFINE_ROOM_HAS_SURJECTIVE_PHYSICAL_DERIVATIVE_ON_EVERY_POINT_AND_ITS_FOUR_BY_FOUR_ZERO_MAXWELL_VALUES_ARE_THE_TRUE_ZERO_FIELD_ON_ALL_TANGENTS_M92
import TOD2_FORWARD_KN_ACTUAL_ON_THE_WHOLE_RAW_COMMUNICATION_DOMAIN_THE_HORIZONTAL_TRANSFORM_IS_A_GENUINE_LORENTZ_METRIC_FROM_ONE_ORIGINAL_LAPSE_AND_THE_ACTUAL_CLOCK_OF_THE_LATER_SECTION_M87
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem kn_actual_the_four_by_four_read_of_a_real_spacetime_box_is_injective_on_every_physical_tensor_value_at_an_event_of_that_room
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (P:ActualAffinePhysicalBox H p)
    (F B:MetricField M) (y:E) (hy:y∈P.dom) (value:P.pullOriginal F y=P.pullOriginal B y):
    F (P.read y).val=B (P.read y).val:=by
  let s:=fun z:E=>(P.read z).val
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  let err:MetricField M:=fun x=>F x-B x
  have rd(X:MetricField M):P.pullOriginal X y=restMassActualNativeSpacetimeTensorPull s X y:=
    kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P X y hy
  rw [rd F,rd B] at value
  have zero:P.pullOriginal err y=0:=by
    rw [rd err]
    ext i j
    change F (s y) (L (eAxis i)) (L (eAxis j))-B (s y) (L (eAxis i)) (L (eAxis j))=0
    exact sub_eq_zero.mpr (congrArg (fun A:FourMatrix=>A i j) value)
  exact sub_eq_zero.mp (kn_actual_one_original_spacetime_affine_box_measurement_of_all_zero_components_of_any_genuine_tensor_is_vanishing_on_the_entire_original_tangent_fiber_with_no_rank_registration P err y hy zero)

theorem kn_actual_all_tangent_vectors_of_the_real_horizontal_second_Maxwell_field_have_its_actual_intrinsic_transformed_metric_Hodge_as_their_complex_companion_in_every_marked_room_including_the_original_ergosurface
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (q:H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let p:H'.outside:=⟨q.val,reg.symm ▸ q.property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let G:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let Z:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∀P:ActualAffinePhysicalBox H' p,(∀z,(P.read z).val=s z) →
    (∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) →
    ∀y∈P.dom,restActualGraphProjection y∈e.target →
      (Z (s y)).2=actualOrientedDual D.orientation G (fun x=>(Z x).1) (s y):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg p o W s G Z ss ei P marked positive y hy target
  let x:=(P.read y).val
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
  have src:x∈H.outside:=reg ▸ (P.read y).property
  have gaps:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un lapse x src
  have ro:P.metric y=g y:=by
    change P.pullOriginal H.g y=restMassActualNativeSpacetimeTensorPull s H.g y
    rw [←show (fun z:E=>(P.read z).val)=s from funext marked]
    exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P H.g y hy
  have norm:P.metric y 0 0=α^2*H.g x (H.T x) (H.T x):=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P y hy]
    change H.g x (α • H.T x) (α • H.T x)=_
    rw [(H.g x (α • H.T x)).map_smul,(H.g x).map_smul]
    change α*(α*H.g x (H.T x) (H.T x))=_
    ring
  have safe:1+g y 0 0≠0:=by rw [←ro,norm];simpa only [sub_neg_eq_add] using gaps.1.ne'
  have good:U y≠0:=by
    intro z
    have v:0<(U y).re:=by
      change 0<((1-knActualRawPhysicalMarkedErnst H D (s y))/2).re
      rw [←marked y];exact gaps.2.1
    rw [z,Complex.zero_re] at v;exact lt_irrefl _ v
  have globalLor:=kn_actual_the_whole_transformed_physical_metric_on_the_original_DOC_has_its_genuine_Lorentz_signature_from_the_first_maximal_lapse_and_true_second_graph_clock_even_in_ergoregions H D σo σ os n un lapse ss
  have pair:=kn_actual_the_global_second_field_in_the_true_spacetime_and_its_companion_are_the_two_Hodge_rows_of_the_intrinsic_transformed_metric_in_each_of_its_own_original_oriented_spatial_graph_charts H D σ e q ss ei P marked positive y hy target safe good
  have read:=kn_actual_one_genuine_spacetime_box_has_the_physical_Hodge_of_any_metric_with_signature_only_on_the_original_exterior_without_a_global_metric_extension_input P o positive G (fun x=>(Z x).1) (fun x hx=>globalLor x (reg ▸ hx)) y hy
  rw [←marked y]
  exact kn_actual_the_four_by_four_read_of_a_real_spacetime_box_is_injective_on_every_physical_tensor_value_at_an_event_of_that_room P (fun z=>(Z z).2) (actualOrientedDual o G (fun z=>(Z z).1)) y hy (pair.symm.trans read)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_all_tangent_vectors_of_the_real_horizontal_second_Maxwell_field_have_its_actual_intrinsic_transformed_metric_Hodge_as_their_complex_companion_in_every_marked_room_including_the_original_ergosurface
