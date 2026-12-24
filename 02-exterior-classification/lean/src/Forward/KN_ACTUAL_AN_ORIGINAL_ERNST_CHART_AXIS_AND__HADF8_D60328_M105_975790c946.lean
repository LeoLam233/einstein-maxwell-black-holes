import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_OLD_ERNST_CHART_ITSELF_PROJECTS_EVERY_EVENT_ONTO_THE_ZERO_TIME_SECTION_AND_ITS_ACTUAL_TRANSFORMED_METRIC_PHY_H23FDBCC28E_M104
import TOD2_FORWARD_KN_ACTUAL_ONE_OLD_ERNST_SOURCE_ROOM_PRODUCES_A_SINGLE_GENUINE_WORKING_PRIMITIVE_WHOSE_HORIZONTAL_FRAME_IS_SMOOTH_EVERYWHERE_AND_R_H212E131811_M103
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive ChartCovariance PairedGeometry SpinClifford KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_original_Ernst_source_with_its_single_spacelike_horizontal_zero_slice_supplies_its_genuine_moving_electrovac_frame_native_metric_shift_curvature_stationary_bracket_and_unit_quotient_axes_everywhere_without_entrywise_assumptions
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
    (∀y,ι y∈Ω → ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
      ∃V:CanonicalRotationPrimitive Ω U K,
        let A:=registeredAngleMetric g U V.angle t
        let b:=fun z=>w z-V.angle t z
        let f:=knActualShiftedHorizontalBasis b
        V.angle t x=w x ∧ ∀z∈Ω,(∀i:Ix4,ContDiffAt ℝ ∞ (f i) z) ∧
          (∀i:Ix3,π (f i.succ z)=endUnitAxis i) ∧
          (∀i j:Ix3,chartB A z (f i.succ z) (f j.succ z)=h (π z) i j) ∧
          (∀i:Ix3,chartB A z (eAxis 0) (f i.succ z)=(h (π z) *ᵥ X (π z)) i) ∧
          (∀i:Ix3,chartTrueFieldBracket (fun _=>eAxis 0) (f i.succ) z=0) ∧
          (∀i j:Ix3,chartTrueFieldBracket (f i.succ) (f j.succ) z=Q (π z) i j • eAxis 0) ∧ (Q (π z)).transpose= -Q (π z):=by
  intro U t D w G SR π ι h X Q pos
  obtain ⟨V,matchAt,all⟩:=kn_actual_a_single_genuine_electrovac_primitive_owns_its_smooth_full_horizontal_stationary_frame_with_the_true_Gauss_metric_and_original_measured_vertical_bracket_on_the_entire_regular_source_not_just_at_the_normalization_event Ω g Er Φ F K P safe x hx
  obtain ⟨_,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have raw:=kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe
  refine ⟨V,matchAt,?_⟩
  intro z hz
  obtain ⟨onZero,_,hRead,xRead,qRead⟩:=raw z hz
  change SR (ι (π z))=SR z at qRead
  obtain ⟨time,smooth,metric,station,br,_,sk⟩:=all z hz
  let f:=knActualShiftedHorizontalBasis (fun y=>w y-V.angle t y)
  let A:=registeredAngleMetric g U V.angle t
  have hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) v:=by
    rw [←hRead]
    exact pos (π z) onZero
  have sy:(G z).transpose=G z:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t z
  refine ⟨smooth,?_,?_,?_,fun i=>station i.succ,?_,?_⟩
  · intro i
    change π (eAxis i.succ+_ • eAxis 0)=_
    rw [map_add,map_smul,rest_actual_graph_projection_axis0,rest_actual_graph_projection_axes,smul_zero,add_zero]
  · intro i j
    change chartB A z (f i.succ z) (f j.succ z)=restMassPhysicalSpatialBlock G (ι (π z)) i j
    rw [hRead]
    exact metric i.succ j.succ
  · intro i
    change chartB A z (eAxis 0) (f i.succ z)=(restMassPhysicalSpatialBlock G (ι (π z)) *ᵥ (actualRecoveryTrueProductShift G (ι (π z))).ofLp) i
    rw [hRead,xRead,←time,metric]
    exact actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G z (conn z hz) (lor z hz) sy hp i
  · intro i j
    change chartTrueFieldBracket (f i.succ) (f j.succ) z=SR (ι (π z)) i j • eAxis 0
    rw [qRead]
    exact br i.succ j.succ
  · change (SR (ι (π z))).transpose= -SR (ι (π z))
    rw [qRead]
    ext i j
    exact sk j.succ i.succ
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_Ernst_source_with_its_single_spacelike_horizontal_zero_slice_supplies_its_genuine_moving_electrovac_frame_native_metric_shift_curvature_stationary_bracket_and_unit_quotient_axes_everywhere_without_entrywise_assumptions
