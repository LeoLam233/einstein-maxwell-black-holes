import TOD2_FORWARD_KN_ACTUAL_THE_TWO_FULL_NATIVE_ROTATED_FIELDS_SATISFY_THE_ORIGINAL_PHYSICAL_FARADAY_LINEAR_COMBINATION_ON_EVERY_FOUR_TANGENT_COLUMNS_WITHOUT_ZERO_SPIN_OR_NONZERO_CHARGE_M92
import TOD2_FORWARD_KN_ACTUAL_ANY_PHYSICAL_COMPLEX_TWO_FORM_AND_ANY_ORIGINAL_SCALAR_WEIGHT_HAVE_ONE_GLOBAL_INTRINSIC_PROJECTIVE_PULL_IN_THE_NATIVE_FOUR_COLUMNS_OF_EACH_TRUE_HORIZONTAL_SECTION_CHART_M92
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_RAW_STATIONARY_SECTION_AND_ITS_REAL_ERNST_GRAVITATIONAL_FIELD_BUILD_ONE_GLOBAL_SECOND_COMPLEX_ELECTROMAGNETIC_TWO_FORM_ON_THE_UNCHANGED_PHYSICAL_SPACETIME_M91
import TOD2_FORWARD_KN_ACTUAL_THE_PHASED_COMPLEX_POTENTIAL_AND_ITS_RATIO_ON_THE_TRUE_ORIGINAL_SECTION_ARE_INDEPENDENT_OF_THE_KILLING_CLOCK_AND_ARE_READ_BY_THE_SAME_REAL_ADM_HARMONIC_TAIL_FIELDS_M89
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

def knActualComplexTwoFormsPlusMultiple (a b:ChartBilinear×ChartBilinear) (c:ℂ):ChartBilinear×ChartBilinear:=
  (a.1+c.re • b.1-c.im • b.2,a.2+c.im • b.1+c.re • b.2)

omit [IsManifold STModel ∞ M] in
theorem kn_actual_taking_four_genuine_physical_columns_commutes_with_address_dependent_complex_linear_combinations_of_two_real_original_pair_fields
    (s:E→M) (a b:M→ChartBilinear×ChartBilinear) (c:M→ℂ) (y:E):
    let f:=fun z=>knActualComplexTwoFormsPlusMultiple (a z) (b z) (c z)
    actualRecoveryNativeOriginalComplexTensor s (fun z=>(f z).1) (fun z=>(f z).2) y=
      addForms (actualRecoveryNativeOriginalComplexTensor s (fun z=>(a z).1) (fun z=>(a z).2) y)
        (scaleForm (c (s y)) (actualRecoveryNativeOriginalComplexTensor s (fun z=>(b z).1) (fun z=>(b z).2) y)):=by
  intro f
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  funext i j
  let v:=L (eAxis i)
  let w:=L (eAxis j)
  let x:=s y
  apply Complex.ext
  · change (a x).1 v w+(c x).re*(b x).1 v w-(c x).im*(b x).2 v w=(_+_*_ : ℂ).re
    rw [Complex.add_re,Complex.mul_re]
    change _=(a x).1 v w+((c x).re*(b x).1 v w-(c x).im*(b x).2 v w)
    ring
  · change (a x).2 v w+(c x).im*(b x).1 v w+(c x).re*(b x).2 v w=(_+_*_ : ℂ).im
    rw [Complex.add_im,Complex.mul_im]
    change _=(a x).2 v w+((c x).re*(b x).2 v w+(c x).im*(b x).1 v w)
    ring

def knActualGlobalOriginalHorizontalFirstFieldAt
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (θ:ℝ) (x:M):ChartBilinear×ChartBilinear:=
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let B:=actualOrientedDual D.orientation H.g T
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  let Y:=knActualComplexPhysicalHorizontalRankAt H D σ T B (fun z=>star ((1-knActualRawPhysicalMarkedErnst H D z)/2))
  knActualComplexTwoFormsPlusMultiple (Y x) (knActualGlobalOriginalHorizontalSecondFieldAt H D σ x) (-(c*knActualOriginalCoulombPotentialAt H D x))

theorem kn_actual_the_entire_first_native_Maxwell_field_is_the_pull_of_one_global_genuine_spacetime_form_constructed_from_its_true_angular_phase_and_the_same_transformed_second_field_before_any_bracket_or_spin_vanishes
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (θ:ℝ) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun x=>α*D.electric x
    let b:=fun x=>α*D.magnetic x
    let HR:=knActualPhysicalCorrectedRealTwo H' o a b
    let HI:=actualCorrectedTwistTwo H' o a b
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let B:=actualOrientedDual D.orientation H.g T
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ s)
    let Φ:=fun z=>c*knActualOriginalCoulombPotentialAt H D (s z)
    let δ:=registeredAngleD U (Real.pi/2)
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g δ
    let Z:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target → 1+g y 0 0≠0 → U y≠0 →
    actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) y=
      registeredAngleFirst U Φ (actualRecoveryNativeOriginalComplexTensor s T B) (actualRecoveryNativeOriginalComplexTensor s HR HI) w (Real.pi/2) y:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg o a b HR HI c T B W s g U Φ δ w Z ss ei target safe un
  let v:=fun x=>star ((1-knActualRawPhysicalMarkedErnst H D x)/2)
  let Y:=knActualComplexPhysicalHorizontalRankAt H D σ T B v
  let Z₂:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
  let F:=actualRecoveryNativeOriginalComplexTensor s T B
  let K:=actualRecoveryNativeOriginalComplexTensor s HR HI
  let t:=Real.pi/2
  let A:=actualRankA stationTime (w t y) (δ y)
  have main:=kn_actual_taking_four_genuine_physical_columns_commutes_with_address_dependent_complex_linear_combinations_of_two_real_original_pair_fields s Y Z₂ (fun x=> -(c*knActualOriginalCoulombPotentialAt H D x)) y
  have vread:=kn_actual_every_original_complex_pair_has_one_intrinsic_complex_weighted_rank_pull_read_in_all_four_derivative_columns_of_each_marked_orbit_chart_with_no_extra_covariance H D σ e T B v y ss ei target safe un
  have zread:=kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section H D σ e y ss ei target safe un
  have id:=kn_actual_each_pair_of_native_horizontal_fields_recovers_the_unshifted_phased_Faraday_pull_by_adding_its_true_untransformed_complex_potential_times_the_second_field_before_any_rigidity U Φ F K w y un
  change actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) y=
    addForms (actualRecoveryNativeOriginalComplexTensor s (fun x=>(Y x).1) (fun x=>(Y x).2) y)
      (scaleForm (-(Φ y)) (actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z₂ x).1) (fun x=>(Z₂ x).2) y)) at main
  change actualRecoveryNativeOriginalComplexTensor s (fun x=>(Y x).1) (fun x=>(Y x).2) y=
    scaleForm (star (U y)) (realFrameComplexPull A (F y)) at vread
  change actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z₂ x).1) (fun x=>(Z₂ x).2) y=registeredAngleSecond U K w t y at zread
  rw [vread,zread] at main
  exact main.trans id.symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_entire_first_native_Maxwell_field_is_the_pull_of_one_global_genuine_spacetime_form_constructed_from_its_true_angular_phase_and_the_same_transformed_second_field_before_any_bracket_or_spin_vanishes
