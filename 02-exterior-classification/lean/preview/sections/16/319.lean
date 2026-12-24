import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213
import TOD2_C30R_ACTUAL_THE_PHYSICAL_SECOND_MAXWELL_COMPANION_ON_THE_WHOLE_NON_MP_KILLING_CYLINDER_IS_THE_PUSHFORWARD_OF_THE_TRUE_ORIENTED_HODGE_ON_THE_VERY_SAME_SPATIAL_SECTION_FROM_ITS_SINGLE_DIRAC_BOOK_M353
import TOD2_C30R_ACTUAL_THE_PHYSICAL_HODGE_AT_AN_ACTUAL_EVENT_DETERMINES_THE_FULL_MAGNETIC_PART_IN_ITS_SAME_ORIENTED_NONPOLAR_CYLINDER_FRAME_AND_AT_THE_ORIGINAL_MASS_SCALE_M354_R3
import TOD2_C30R_ACTUAL_THE_REAL_ORIENTED_POLAR_SECTION_FRAME_AND_THE_ACTUAL_NONZERO_KILLING_TIME_READ_ALL_STATIONARY_TENSORS_WITH_THE_SAME_DIMENSIONFUL_ELECTRIC_AND_MAGNETIC_COLUMNS_M374_R5

/-! Read the second complex field in an actual Killing orbit chart. The source G supplies the Hodge on the real section. Its orientation and its three normalized columns are those of that section. Only the electric component and the metric have to be measured on the raw polar map. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic Inverse StationaryTransform StationaryRotation StationaryRicci ChartCovariance KNConverse ConverseGlue
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_the_real_transformed_Maxwell_and_the_real_cylinder_metric_on_the_original_polar_flow_backchart_force_the_entire_complex_self_dual_reading_at_its_arbitrary_Killing_time_with_no_magnetic_model_input
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K₀ q) (E₁ q) (X q) (db q) (b₀ q))
    (m Δ a sc:ℝ) (mp:0<m) (dn:Δ≠0) (sp:0<sc)
    (s:SpaceModel→M) (q:OrbitSpace H.flow H.outside) (back:E→M) (y:E)
    (origin:s (restActualGraphProjection y)=(σ q).val)
    (sd:MDifferentiableAt NativeSpaceModel STModel s (restActualGraphProjection y))
    (hand:restMassActualNativeSectionPointSign H D.orientation s (restActualGraphProjection y)=1)
    (same:back=ᶠ[𝓝 y](fun h:E=>H.flow.eval ((m*D.a⁻¹)*h 0) (s (restActualGraphProjection h)))):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let G:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let F:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    let J:=mfderiv NativeSpaceTimeModel STModel back y
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀v w:E,G (back y) (J v) (J w)=m^2*cylinderMetric Δ a sc v.ofLp w.ofLp) →
    (∀v w:E,m⁻¹*(F (back y)).1 (J v) (J w)=wedgeEval (fun z:Inverse.V4=>z 1) (fun z=>z 0) v.ofLp w.ofLp) →
      ∀v w:E,(m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (F (back y)) (J v) (J w)=cylinderSelfDual a sc v.ofLp w.ofLp:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro G F J ss ec ei metric electric
  let z:=restActualGraphProjection y
  let x:=s z
  let L:=knActualNormalizedPolarSectionFrame H s z D.a⁻¹ m
  let E₀:MetricField M:=fun k=>(F k).1
  let B₀:MetricField M:=fun k=>(F k).2
  have rr:x=(σ q).val:=origin
  have hx:x∈H.outside:=rr.symm ▸ (σ q).property
  have own:B₀ x=actualOrientedDual D.orientation G E₀ x:=by
    rw [rr]
    exact (kn_actual_the_single_original_dirac_source_at_each_marked_orbit_determines_the_entire_imaginary_second_Maxwell_tensor_on_that_actual_section_and_its_value_on_every_original_Killing_translate_without_any_extra_Hodge_identification H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source ss ec ei q).1
  have plus:=kn_actual_the_determinant_of_the_real_mass_and_clock_normalized_polar_section_frame_is_positive_against_the_original_physical_spacetime_Hodge_as_soon_as_its_actual_section_handedness_is_positive H D.orientation s z D.a⁻¹ m (inv_pos.mpr D.a0) mp sd hand
  have all:=kn_actual_the_genuine_full_nonpolar_back_map_transports_every_stationary_physical_two_tensor_to_the_single_actual_section_frame_with_its_exact_squared_mass_factor_on_all_original_tangent_pairs H s back y m D.a⁻¹ mp sd hx same
  have gStat:=kn_actual_the_genuine_global_transformed_original_metric_is_stationary_in_all_spacetime_directions_for_the_same_complete_Killing_flow_and_the_same_section_even_at_its_ergosurface H D σ ss
  have fStat:=(kn_actual_the_real_section_clock_and_the_original_four_physical_source_forms_force_both_global_projectively_rotated_Maxwell_fields_to_be_stationary_in_their_two_real_parts_on_the_entire_original_DOC H D σ θ ss).2
  let read:=knActualPhysicalTangentMatrix L
  have gc(v w:E):G x (L v) (L w)=cylinderMetric Δ a sc v.ofLp w.ofLp:=
    mul_left_cancel₀ (pow_ne_zero 2 mp.ne') ((all G gStat v w).symm.trans (metric v w))
  have imass:m⁻¹*m^2=m:=by rw [pow_two,←mul_assoc,inv_mul_cancel₀ mp.ne',one_mul]
  have el(v w:E):m*E₀ x (L v) (L w)=wedgeEval (fun z:Inverse.V4=>z 1) (fun z=>z 0) v.ofLp w.ofLp:=by
    have e:=electric v w
    change m⁻¹*E₀ (back y) (J v) (J w)=_ at e
    rwa [all E₀ fStat.1,←mul_assoc,imass] at e
  have axe(i:Ix4):(eAxis i).ofLp=frameUnit i:=by
    funext t
    by_cases h : i=t
    · subst t
      simp [eAxis,frameUnit]
    · simp [eAxis,frameUnit,h,Ne.symm h]
  have gr:read (G x)=actualRoundCylinderMetricMatrix Δ a sc:=by
    ext i j
    change G x (L (eAxis i)) (L (eAxis j))=_
    rw [gc,axe,axe,←actual_round_transformed_metric_arbitrary,frameTwoEval_axes]
  have eR:m • read (E₀ x)=actualKNSeedElectricTwo:=by
    ext i j
    change m*E₀ x (L (eAxis i)) (L (eAxis j))=_
    rw [el,axe,axe,←actual_round_transformed_electric_arbitrary,frameTwoEval_axes]
  have hodge:=kn_actual_the_genuine_physical_cylinder_metric_and_its_single_radial_electric_measurement_determine_every_velocity_pair_of_the_mass_scaled_imaginary_second_Maxwell_tensor_at_that_same_oriented_spacetime_event D.orientation G E₀ x hx L m Δ a sc dn sp plus gr eR
  intro v w
  have br:m⁻¹*B₀ (back y) (J v) (J w)=sc*wedgeEval (fun z:Inverse.V4=>z 2) (fun z=>z 3-a*z 0) v.ofLp w.ofLp:=by
    rw [all B₀ fStat.2,←mul_assoc,imass,own]
    exact hodge v w
  have er:=electric v w
  let W : ℂ := knActualIntrinsicComplexPairRead (F (back y)) (J v) (J w)
  have lr : ((m⁻¹:ℂ)*W).re=m⁻¹*E₀ (back y) (J v) (J w) := by
    rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  have li : ((m⁻¹:ℂ)*W).im=m⁻¹*B₀ (back y) (J v) (J w) := by
    rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rfl
  have rr : (cylinderSelfDual a sc v.ofLp w.ofLp).re =
      wedgeEval (fun z:Inverse.V4=>z 1) (fun z=>z 0) v.ofLp w.ofLp := by simp [cylinderSelfDual]
  have ri : (cylinderSelfDual a sc v.ofLp w.ofLp).im =
      sc*wedgeEval (fun z:Inverse.V4=>z 2) (fun z=>z 3-a*z 0) v.ofLp w.ofLp := by simp [cylinderSelfDual]
  apply Complex.ext
  · exact lr.trans (er.trans rr.symm)
  · exact li.trans (br.trans ri.symm)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_transformed_Maxwell_and_the_real_cylinder_metric_on_the_original_polar_flow_backchart_force_the_entire_complex_self_dual_reading_at_its_arbitrary_Killing_time_with_no_magnetic_model_input
