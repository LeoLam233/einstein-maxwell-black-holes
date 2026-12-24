import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_STATIONARY_SPACETIME_OWNS_THE_UNINTEGRATED_CURVATURE_AND_PAIRED_ELECTRIC_FLUX_AS_TWO_GLOBAL_TENSORS_USING__H0B7320BB59_M99
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_FIELD_IS_PAIRED_WITH_ITS_INTRINSIC_SPACETIME_HODGE_FOR_THE_ACTUAL_TRANSFORMED_LORENTZ_METRIC_ON_ALL_MARKED_GRAPH_ROOMS_FROM_ONLY_THE_FIRST_STRICT_LAPSE_M93
import TOD2_FORWARD_KN_ACTUAL_THE_FIRST_CHARGE_ROTATED_SPACETIME_TWO_FORM_IS_CONSTRUCTED_ON_THE_ORIGINAL_MANIFOLD_WITH_ITS_TRUE_SECOND_FIELD_AND_RAW_POTENTIAL_AND_NOT_PASSED_IN_AS_A_GAUSS_SLOT_M93
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import TOD2_FORWARD_KN_ACTUAL_THE_MARKED_RAW_SOURCE_EQUATIONS_HOLD_FOR_THE_LITERAL_NATIVE_GAUGE_ROTATED_FARADAY_AND_ITS_OWN_ORIENTED_PHYSICAL_DUAL_IN_EVERY_GIVEN_POSITIVE_ADM_BOX_M85
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]



open KNConverse
theorem kn_actual_the_original_horizontal_projective_Maxwell_Gauss_book_gives_every_true_spatial_component_of_the_global_paired_electric_form_and_the_unintegrated_curvature_not_just_the_cyclic_Hodge_density_on_each_genuine_positive_source_room
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (lapse:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (θ:ℝ) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (q:H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let p:H'.outside:=⟨q.val,reg.symm ▸ q.property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∀P:ActualAffinePhysicalBox H' p,(∀z,(P.read z).val=s z) →
    (∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) →
    ∀y∈P.dom,restActualGraphProjection y∈e.target →
      let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
      let t:=Real.pi/2
      let a:=fun z=>α*D.electric z
      let b:=fun z=>α*D.magnetic z
      let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)
      let K:=P.originalCorrected a b
      let Z:=registeredAngleSecond U K (fun _=>w) t
      let C:=actualRecoveryPrescribedNativeSpatialCurvature w U K
      let β:=(writtenAngleQSecond (U y) t).im
      (∀i j:Ix3,restMassActualNativeSpacetimeTensorPull s (fun x=>(R x).1) y i.succ j.succ=C y i j) ∧
        ∀i j:Ix3,restMassActualNativeSpacetimeTensorPull s (fun x=>(R x).2) y i.succ j.succ=
          (Z y i.succ j.succ).im-(β/2)*C y i j:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg p o W s R ss ei P marked positive y hy target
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
  let a:=fun z=>α*D.electric z
  let b:=fun z=>α*D.magnetic z
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let B:=actualOrientedDual D.orientation H.g T
  let F:=actualRecoveryNativeOriginalComplexTensor s T B
  let Hc:=P.originalCorrected a b
  let HR:=knActualPhysicalCorrectedRealTwo H' o a b
  let HI:=actualCorrectedTwistTwo H' o a b
  let U₀:=knActualRawPhysicalMarkedErnst H D∘s
  let φ:=fun z=>c*P.originalPhi a b z
  let ψ:=fun z=>c*knActualOriginalCoulombPotentialAt H D (s z)
  let t:=Real.pi/2
  let δ:=registeredAngleD U t
  let w₀:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric P.metric δ
  let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g δ
  have read(F₀:MetricField M):P.pullOriginal F₀ y=restMassActualNativeSpacetimeTensorPull s F₀ y:=by
    rw [←show (fun z:E=>(P.read z).val)=s from funext marked]
    exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P F₀ y hy
  have srcR:ActualOriginalRotationChart P.dom P.metric U₀ φ F Hc:=by
    change ActualOriginalRotationChart P.dom P.metric (knActualRawPhysicalMarkedErnst H D∘s) φ (actualRecoveryNativeOriginalComplexTensor s T B) Hc
    rw [←show (fun z:E=>(P.read z).val)=s from funext marked]
    exact (kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ p P positive).2
  have hr:Hc y=actualRecoveryNativeOriginalComplexTensor s HR HI y:=by
    rw [←show (fun z:E=>(P.read z).val)=s from funext marked]
    exact kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns P o positive a b y hy
  have ph:φ y=ψ y:=by
    change c*Complex.mk (a x) (b x)=c*Complex.mk (a (s y)) (b (s y));rw [←marked y]
  have ew:w₀ t y=w t y:=by unfold w₀ w actualRecoveryNativeGaugeFromOldMetric;rw [ro]
  let Z₁:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
  let Z₂:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
  let A:=registeredAngleFirst U φ F Hc w₀ t
  let B₀:=registeredAngleSecond U Hc w₀ t
  let β₀:=fun x:M=>(writtenAngleQSecond ((1-knActualRawPhysicalMarkedErnst H D x)/2) t).im
  let q₀:=fun x:M=>writtenAngleQFirst ((1-knActualRawPhysicalMarkedErnst H D x)/2) (c*knActualOriginalCoulombPotentialAt H D x) t
  let m₀:=fun x:M=>(1+H.g x (α • H.T x) (α • H.T x))/(2*Complex.normSq ((1-knActualRawPhysicalMarkedErnst H D x)/2))
  have p1:=kn_actual_the_entire_first_native_Maxwell_field_is_the_pull_of_one_global_genuine_spacetime_form_constructed_from_its_true_angular_phase_and_the_same_transformed_second_field_before_any_bracket_or_spin_vanishes H D σ e θ y ss ei target safe good
  have p2:=kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section H D σ e y ss ei target safe good
  have f1:A y=registeredAngleFirst U ψ F (actualRecoveryNativeOriginalComplexTensor s HR HI) w t y:=by
    unfold A registeredAngleFirst rankScaledField rankUnscaledField
    dsimp only
    rw [ew,ph,hr]
  have f2:B₀ y=registeredAngleSecond U (actualRecoveryNativeOriginalComplexTensor s HR HI) w t y:=by
    unfold B₀ registeredAngleSecond rankScaledField rankUnscaledField
    dsimp only
    rw [ew,hr]
  let m:=(1+P.metric y 0 0)/(2*δ y)
  let q':=writtenAngleQFirst (U y) (φ y) t
  have nr:P.metric y 0 0=H.g (s y) (α • H.T (s y)) (α • H.T (s y)):=by
    rw [←marked y];exact kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P y hy
  have mr:m₀ (s y)=m:=by
    have den:δ y=Complex.normSq (U y):=by change Complex.normSq (chiAngle (U y) t)=_;rw [kn_sZero_actual_angle_uses_U]
    change (1+H.g (s y) (α • H.T (s y)) (α • H.T (s y)))/(2*Complex.normSq (U y))=(1+P.metric y 0 0)/(2*δ y)
    rw [nr,den]
  have qr:q₀ (s y)=q':=by change writtenAngleQFirst (U y) (ψ y) t=writtenAngleQFirst (U y) (φ y) t;rw [ph]
  have put:=kn_actual_both_original_curvature_and_paired_electric_spacetime_tensors_pull_back_to_their_exact_written_rows_on_all_four_columns_of_any_genuine_map_into_the_original_spacetime s Z₁ Z₂ m₀ β₀ q₀ y
  let W₁:=restMassActualNativeSpacetimeTensorPull s (fun x=>(R x).1) y
  let W₂:=restMassActualNativeSpacetimeTensorPull s (fun x=>(R x).2) y
  let P₁:=actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z₁ x).1) (fun x=>(Z₁ x).2) y
  let P₂:=actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z₂ x).1) (fun x=>(Z₂ x).2) y
  change W₁=knActualElectromagneticCurvatureFourRead (m₀ (s y)) (q₀ (s y)) P₁ P₂ ∧ W₂=knActualOriginalElectricBookTwoRead (m₀ (s y)) (β₀ (s y)) (q₀ (s y)) P₁ P₂ at put
  have r1:P₁=A y:=p1.trans f1.symm
  have r2:P₂=B₀ y:=p2.trans f2.symm
  rw [mr,qr,r1,r2] at put
  have plus:0<1+P.metric y 0 0:=by rw [norm];simpa only [sub_neg_eq_add] using gaps.1
  have readC:=kn_actual_every_original_raw_room_reads_its_unintegrated_horizontal_curvature_and_its_paired_electric_density_as_spatial_restrictions_of_the_same_two_projective_spacetime_fields_without_gluing_any_gauge_primitives P.dom P.metric U₀ φ F Hc srcR y hy plus
  let C:=actualRecoveryPrescribedNativeSpatialCurvature (w₀ t) U Hc y
  constructor
  · intro i j
    change W₁ i.succ j.succ=C i j
    rw [put.1];exact readC.2.1 i j
  · intro i j
    change W₂ i.succ j.succ=(B₀ y i.succ j.succ).im-(β₀ (s y)/2)*C i j
    rw [put.2]
    change (B₀ y i.succ j.succ).im-(β₀ (s y)/2)*knActualElectromagneticCurvatureFourRead m q' (A y) (B₀ y) i.succ j.succ=_
    rw [show knActualElectromagneticCurvatureFourRead m q' (A y) (B₀ y) i.succ j.succ=C i j from readC.2.1 i j]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_horizontal_projective_Maxwell_Gauss_book_gives_every_true_spatial_component_of_the_global_paired_electric_form_and_the_unintegrated_curvature_not_just_the_cyclic_Hodge_density_on_each_genuine_positive_source_room
