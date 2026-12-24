import TOD2_FORWARD_KN_ACTUAL_THE_COMPLETE_NONSTATIC_GAUSS_LAW_ON_THE_ONE_PHYSICAL_NORMAL_CHART_ALSO_KEEPS_THE_ACTUAL_COORDINATE_MAP_SMOOTH_INVERSE_F_H88D7A26C1E_M112
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ERNST_SOURCE_AND_ITS_SPACELIKE_ORIGINAL_SECTION_AUTOMATICALLY_GENERATE_BOTH_THE_UNIT_NORMAL_AND_THE_CURL_IN_THE_SAME_ORIENTED_GAUSS_COORDINATES_M107
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_NONSTATIC_ELECTROVAC_GAUSS_SCALAR_IN_ITS_OWN_NONLINEAR_NORMAL_CHART_IS_PAID_BY_ITS_TRUE_GRAM_SHIFT_CURVATU_H4C3380403B_M105
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ERNS_TANGENTIAL_ZERO_CLOCK_SECTION_PRODUCES_ITS_SIMULTANEOUS_SMOOTH_SPATIAL_GRAM_SHIFT_AND_PRESCRIBED_MAXW_HC2A2DBFD13_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_METRIC_SHIFT_AND_DENSITIZED_CURVATURE_OF_A_POSITIVE_SPATIAL_NORMAL_ROOM_REMAIN_SMOOTH_POSITIVE_NATIVE_QUOTIENT_DATA_IN_THE_SAME_FORWARD_RECHART_M103
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_RICCI_SCALAR_AND_INTRINSIC_DIVERGENCE_OF_THE_RAISED_CURVATURE_TIMES_SHIFT_IN_ANY_REGULAR_NATIVE_ROOM_EQUAL__H65DA7D2234_M109
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRANSFORMED_TRUE_MAXWELL_FORMS_AND_THE_GENUINE_METRIC_HAVE_THE_SAME_VALUES_AND_ALL_FOUR_PHYSICAL_NORMAL_READING_H70DC930A7A_M108
import TOD2_FORWARD_KN_ACTUAL_THE_SYMMETRIZED_TRUE_GAUSS_SHAPE_OF_THE_ONE_NATIVE_POINT_MATCHED_MAXWELL_REPRESENTATIVE_AFTER_THE_NONLINEAR_SPATIAL_REC_H886E9995BF_M111
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_MARKED_SPATIAL_NORMAL_COORDINATES_TRANSFER_THE_GENUINE_SCALAR_CURVATURE_RAISED_SHIFT_CURL_DIVERGENCE_AND_BOTH_FRAME_VECTORS_IN_ONE_SAME_CHART_M115
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_SIGNED_EINSTEIN_MAXWELL_GAUSS_SLOTS_TRANSFER_AS_ONE_FINITE_EXPRESSION_WITH_THE_TRUE_NONDROPPED_SECOND_FUNDAMENTAL_TRACE_AND_THE_RAISED_CURVATURE_DIVERGENCE_M113
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford SwitchedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

-- The original LDH first reached the old 4.8M elaboration counter at a
-- costly whole-metric rewrite. Keep this budget local to this one full Gauss law.
set_option maxHeartbeats 12000000 in
theorem kn_actual_the_original_positive_horizontal_section_on_its_true_zero_clock_has_the_full_intrinsic_scalar_Gauss_identity_with_native_Ricci_its_native_raised_twist_shift_divergence_and_the_actual_corrected_original_shape_and_both_physical_fields_before_any_spinor
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let SR:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let π:=restActualGraphProjection
    let ι:=restTimeWrittenSlice 0
    let h:=fun y=>restMassPhysicalSpatialBlock G (ι y)
    let X:=fun y=> (actualRecoveryTrueProductShift G (ι y)).ofLp
    let Q:=fun y=>SR (ι y)
    let Nw:=fun _:ℝ=>w
    let M:=knActualNativeHorizontalSpinTetrad G x
    let L:=actualRecoveryNativeSpatialFrameBlock M
    let K₀:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G SR M x
    let v:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G x).ofLp
    let c₀:=actualRecoveryNativeCurvatureInTrueFrame (SR x) M
    let Z:=fun y=>(h y)⁻¹ *ᵥ (Q y *ᵥ X y)
    let Fnw:=readRealTwo (registeredAngleFirst U Φ F K Nw t)
    let Fsw:=readRealTwo (registeredAngleSecond U K Nw t)
    let e:=fun B:Cov2=>actualPairElectricWritten B x M
    let m:=fun B:Cov2=>actualPairMagneticWritten G B x M 1
    let qa:=writtenAngleQFirst (U x) (Φ x) t
    let za:=writtenAngleQSecond (U x) t
    let Na:=restMassTrueGraphLapse G x
    (∀y,ι y∈Ω → ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
      actualNativeFullScalarCurvature h (π x)/2=
        sq3 (e Fsw)+sq3 (m Fsw)+(sq3 (e Fnw)+sq3 (m Fnw))+
        (matrixSq K₀-(∑i:Ix3,K₀ i i)^2)/2-actualHorizontalIntrinsicDivergence h Z (π x)-
        (Na^2*sq3 c₀+(dot3 v c₀)^2)/4+dot3 c₀ (za.re • m Fsw+qRaw qa.re qa.im (e Fnw) (m Fnw)-za.im • e Fsw):=by
  intro U t D w G SR π ι h X Q Nw M L K₀ v c₀ Z Fnw Fsw e m qa za Na hp
  obtain ⟨V,f,inv,fs,j0,jpos,sd,mt,fx,g0,k0,dk,gauss⟩:=
    kn_actual_the_full_same_Ernst_Gauss_identity_keeps_its_own_selected_normal_coordinate_Jacobian_smoothness_normal_coframe_and_inverse_germ_together_with_the_actual_canonical_primitive Ω g Er Φ F K P safe x hx hp
  let A:=registeredAngleMetric g U V.angle t
  let b:=fun z=>w z-V.angle t z
  let base:=knActualShiftedHorizontalBasis b
  let n:=fun z=>knActualMovingHorizontalVector base z (restMassTrueGraphNormal G z)
  let σ:E→SpaceModel:=(fun y:SpaceModel=>inv.symm y)∘π
  let J:=actualSpatialJacobian f
  let W:=knActualHorizontalBasisChange (fun i:Ix3=>base i.succ) (fun a i z=>J (σ z) a i)
  let k:=actualCoordinatePull f h
  let X':=fun y=>(J y)⁻¹ *ᵥ X (f y)
  let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
  obtain ⟨positive,jAt,x0,c0,sc,di⟩:=kn_actual_the_true_spatial_normal_coordinate_of_the_original_Ernst_horizontal_section_reads_the_full_native_Ricci_and_the_same_raised_curvature_on_shift_divergence_with_both_frame_vectors_registered Ω g Er Φ F K P safe x hx f hp fs j0 jpos fx k0 dk
  have coef(a i:Ix3):DifferentiableAt ℝ (fun z=>J (σ z) a i) x:=by
    let L₁:(SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis i))
    have ss:ContDiffAt ℝ ∞ (fun y=>L₁ (fderiv ℝ f y)) (σ x):=L₁.contDiff.contDiffAt.comp _ (fs.contDiffAt.fderiv_right (m:=∞) (by simp))
    have eq:(fun z=>J (σ z) a i)=(fun z=>L₁ (fderiv ℝ f (σ z))):=funext (fun z=>actual_spatial_transfer_axis _ a i)
    rw [eq];exact (ss.comp x sd).differentiableAt (by simp)
  have atJac:J (0:SpaceModel)=L:=jAt
  have jac:J (σ x)=L:=(congrArg J (show σ x=(0:SpaceModel) from g0)).trans atJac
  have cols(a i:Ix3):J (σ x) a i=L a i:=
    congrArg (fun B:SpinRealMatrix=>B a i) jac
  have khEq:=kn_actual_for_every_true_point_matched_electrovac_primitive_and_positive_physical_horizontal_section_the_symmetrized_normal_shape_of_the_actual_recharted_Gauss_frame_is_exactly_the_same_original_spin_slot_KH_before_any_cost_can_vanish Ω g Er Φ F K P safe x hx V (fun a i y=>J (σ y) a i) mt coef cols positive
  let Zv₂:=readRealTwo (registeredAngleSecond U K V.angle t)
  let Zv₁:=readRealTwo (registeredAngleFirst U Φ F K V.angle t)
  -- Both observers in the parent Gauss equality use the same G and M.  Equality of
  -- the actual field matrices at x suffices; no rewrite under a matrix inverse.
  have sameV:V.angle t x=Nw t x:=mt
  have fld:=kn_actual_any_two_genuine_vertical_primitives_which_agree_at_one_original_event_give_the_same_values_of_both_transformed_complex_fields_and_all_four_real_normal_Maxwell_readings_in_the_identical_physical_tetrad g U Φ F K V.angle Nw t x M 1 sameV
  let reM:Two→FourMatrix:=fun A=>fun i j=>(A i j).re
  have point₁:Zv₁ x=Fnw x:=congrArg reM fld.2.1
  have point₂:Zv₂ x=Fsw x:=congrArg reM fld.2.2.1
  let electricAt:FourMatrix→Tangent:=fun B=>sameNormalElectric (M.transpose*B*M)
  let magneticAt:FourMatrix→Tangent:=fun B=>sameNormalElectric (M.transpose*physicalPointDual (G x) B 1*M)
  let Hn:=knActualNonlinearAmbientNormalShapeRow A W n
  let Kc:M3:=fun i j=>(Hn i j x+Hn j i x)/2
  have KH:Kc=K₀:=khEq
  have ea:e Zv₁=e Fnw:=congrArg electricAt point₁
  have eb:e Zv₂=e Fsw:=congrArg electricAt point₂
  have ma:m Zv₁=m Fnw:=congrArg magneticAt point₁
  have mb:m Zv₂=m Fsw:=congrArg magneticAt point₂
  exact kn_actual_the_native_nonstatic_scalar_Gauss_law_is_preserved_by_equality_of_the_metric_scalar_its_signed_divergence_full_corrected_shape_and_all_original_fields_and_potential_values
    (actualHorizontalIntrinsicScalar k 0) (actualNativeFullScalarCurvature h (π x))
    (actualHorizontalIntrinsicDivergence k (fun y=>cross3 (X' y) (c' y)) 0) (actualHorizontalIntrinsicDivergence h Z (π x))
    Na Kc K₀ (X' 0) v (c' 0) c₀ (m Zv₁) (m Fnw) (m Zv₂) (m Fsw) (e Zv₁) (e Fnw) (e Zv₂) (e Fsw) qa za
    sc di KH x0 c0 ma mb ea eb gauss
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_positive_horizontal_section_on_its_true_zero_clock_has_the_full_intrinsic_scalar_Gauss_identity_with_native_Ricci_its_native_raised_twist_shift_divergence_and_the_actual_corrected_original_shape_and_both_physical_fields_before_any_spinor
