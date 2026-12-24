import TOD2_FORWARD_KN_ACTUAL_THE_COMPLETE_NONSTATIC_GAUSS_LAW_ON_THE_ONE_PHYSICAL_NORMAL_CHART_ALSO_KEEPS_THE_ACTUAL_COORDINATE_MAP_SMOOTH_INVERSE_F_H88D7A26C1E_M112
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ERNST_SOURCE_AND_ITS_SPACELIKE_ORIGINAL_SECTION_AUTOMATICALLY_GENERATE_BOTH_THE_UNIT_NORMAL_AND_THE_CURL_IN_THE_SAME_ORIENTED_GAUSS_COORDINATES_M107
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_NONSTATIC_ELECTROVAC_GAUSS_SCALAR_IN_ITS_OWN_NONLINEAR_NORMAL_CHART_IS_PAID_BY_ITS_TRUE_GRAM_SHIFT_CURVATU_H4C3380403B_M105
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ERNS_TANGENTIAL_ZERO_CLOCK_SECTION_PRODUCES_ITS_SIMULTANEOUS_SMOOTH_SPATIAL_GRAM_SHIFT_AND_PRESCRIBED_MAXW_HC2A2DBFD13_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_METRIC_SHIFT_AND_DENSITIZED_CURVATURE_OF_A_POSITIVE_SPATIAL_NORMAL_ROOM_REMAIN_SMOOTH_POSITIVE_NATIVE_QUOTIENT_DATA_IN_THE_SAME_FORWARD_RECHART_M103
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_RICCI_SCALAR_AND_INTRINSIC_DIVERGENCE_OF_THE_RAISED_CURVATURE_TIMES_SHIFT_IN_ANY_REGULAR_NATIVE_ROOM_EQUAL__H65DA7D2234_M109
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_TRANSFORMED_TRUE_MAXWELL_FORMS_AND_THE_GENUINE_METRIC_HAVE_THE_SAME_VALUES_AND_ALL_FOUR_PHYSICAL_NORMAL_READING_H70DC930A7A_M108
import TOD2_FORWARD_KN_ACTUAL_THE_SYMMETRIZED_TRUE_GAUSS_SHAPE_OF_THE_ONE_NATIVE_POINT_MATCHED_MAXWELL_REPRESENTATIVE_AFTER_THE_NONLINEAR_SPATIAL_REC_H886E9995BF_M111
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford SwitchedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_spatial_normal_coordinate_of_the_original_Ernst_horizontal_section_reads_the_full_native_Ricci_and_the_same_raised_curvature_on_shift_divergence_with_both_frame_vectors_registered
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω) (f:SpaceModel→SpaceModel):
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
    let L:=actualRecoveryNativeSpatialFrameBlock (knActualNativeHorizontalSpinTetrad G x)
    let v:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G x).ofLp
    let c₀:=actualRecoveryNativeCurvatureInTrueFrame (SR x) (knActualNativeHorizontalSpinTetrad G x)
    let Z:=fun y=>(h y)⁻¹ *ᵥ (Q y *ᵥ X y)
    let J:=actualSpatialJacobian f
    let k:=actualCoordinatePull f h
    let X':=fun y=>(J y)⁻¹ *ᵥ X (f y)
    let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
    (∀y,ι y∈Ω → ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
    ContDiff ℝ ∞ f → J 0=actualSpinFrame (h (π x)) → 0<(J 0).det →
    f 0=π x → k 0=1 → (∀i j b,normCutSpatialPartial (fun z=>k z i j) 0 b=0) →
      (∀u:Tangent,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) u) ∧
      J 0=L ∧ X' 0=v ∧ c' 0=c₀ ∧
      actualHorizontalIntrinsicScalar k 0=actualNativeFullScalarCurvature h (π x) ∧
      actualHorizontalIntrinsicDivergence k (fun y=>cross3 (X' y) (c' y)) 0=actualHorizontalIntrinsicDivergence h Z (π x):=by
  intro U t D w G SR π ι h X Q L v c₀ Z J k X' c' hp fs j0 jpos fx k0 dk
  let Nw:=fun _:ℝ=>w
  let U₃: Set SpaceModel:=(ι∘f) ⁻¹' Ω ∩ (fun y=>(J y).det) ⁻¹' Set.Ioi 0
  have contJ(a i:Ix3):Continuous (fun y=>J y a i):=by
    let L: (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis i))
    have val:(fun y=>J y a i)=(fun y=>L (fderiv ℝ f y)):=funext (fun y=>actual_spatial_transfer_axis _ a i)
    rw [val]
    exact L.continuous.comp (fs.continuous_fderiv (by simp))
  have jcont:Continuous J:=continuous_pi (fun a=>continuous_pi (contJ a))
  have icont:Continuous ι:=continuous_iff_continuousAt.mpr fun y=>(rest_time_written_slice_hasFDerivAt 0 y).continuousAt
  have ou:IsOpen U₃:=(P.ernst.isOpen.preimage (icont.comp fs.continuous)).inter (isOpen_Ioi.preimage jcont.matrix_det)
  have zz:ι (π x)∈Ω:=(kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe x hx).1
  have zu:(0:SpaceModel)∈U₃:=⟨by change ι (f 0)∈Ω;rw [fx];exact zz,jpos⟩
  have reg:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  obtain ⟨_,_,hRead,xRead,qRead⟩:=kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe x hx
  have sys:(G x).transpose=G x:=actual_registered_metric_symmetry g U Nw P.gSymm t x
  have positive:∀u:Tangent,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) u:=by rw [←hRead];exact hp (π x) zz
  have pref:=(kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G x (reg.2.2 x hx) (reg.2.1 x hx) sys positive).2.2.2.2.2
  have jAt:J 0=L:=by rw [show J 0=actualSpinFrame (h (π x)) from j0,show h (π x)=restMassPhysicalSpatialBlock G x from hRead];exact pref.symm
  have Xorig:X (π x)=(actualRecoveryTrueProductShift G x).ofLp:=congrArg (fun a:SpaceModel=>a.ofLp) xRead
  have corig:Q (π x)=SR x:=qRead
  have x0:X' 0=v:=by change (J 0)⁻¹ *ᵥ X (f 0)=_;rw [fx,Xorig,jAt]
  have c0:c' 0=c₀:=by
    change horizontalCurvatureDensityRead (Real.sqrt (k 0).det) ((J 0).transpose*Q (f 0)*J 0)=_
    rw [k0,Matrix.det_one,Real.sqrt_one,fx,corig,jAt]
    rfl
  have oldO:IsOpen (ι ⁻¹' Ω):=P.ernst.isOpen.preimage icont
  have old(y:SpaceModel)(hy:ι y∈Ω):=kn_actual_one_original_Ernst_box_gives_joint_smoothness_of_its_own_zero_clock_spatial_metric_true_shift_and_measured_vertical_Maxwell_curvature_at_every_spacelike_event Ω g Er Φ F K P safe y hy (hp y hy)
  have norm:=kn_actual_the_two_intrinsic_Gauss_quantities_on_the_true_unrecharted_physical_horizontal_section_are_exactly_the_true_Ricci_scalar_and_the_raised_twist_shift_divergence_obtained_in_its_own_spatial_normal_chart (ι ⁻¹' Ω) U₃ oldO ou h Q X f fs (fun _ hy=>hy.1) (fun _ hy=>hy.2)
    (fun i j y hy=>((old y hy).1 i j).contDiffWithinAt) (fun i j y hy=>((old y hy).2.2.1 i j).contDiffWithinAt)
    (fun i y hy=>((old y hy).2.1 i).contDiffWithinAt) (fun y hy=>(old y hy).2.2.2.1) (fun y hy=>(old y hy).2.2.2.2)
    hp 0 zu k0 (fun d i j=>dk i j d)
  have sc:actualHorizontalIntrinsicScalar k 0=actualNativeFullScalarCurvature h (π x):=by simpa only [fx] using norm.1
  have di:actualHorizontalIntrinsicDivergence k (fun y=>cross3 (X' y) (c' y)) 0=actualHorizontalIntrinsicDivergence h Z (π x):=by simpa only [fx] using norm.2
  exact ⟨positive,jAt,x0,c0,sc,di⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_spatial_normal_coordinate_of_the_original_Ernst_horizontal_section_reads_the_full_native_Ricci_and_the_same_raised_curvature_on_shift_divergence_with_both_frame_vectors_registered
