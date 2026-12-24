import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_HORIZONTAL_SLICE_OWNS_AT_EVERY_EVENT_A_REAL_SMOOTH_LOCAL_TWO_FIELD_ELECTROVAC_GAUGE_WITH_THE_SAME_METRIC_AND_BOTH_FULL_FIELDS_AND_ALL_FOUR_POTENTIAL_ROWS_M92
import integration_tod3.RecoveryActualTheGenuineStaticGaugeMeasuresItsThreePhysicalCurvatureRowsBeforeAnyPrimitiveExists
import integration_tod3.RestActualTrueHarmonicSlice
import integration_tod3.PairedFluxActualHorizontalSameDivergence
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic StationaryTransform StationaryRicci StationaryRotation StationaryPrimitive KNConverse SwitchedFlux Set Filter
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_three_horizontal_curvature_slots_of_the_original_pre_cost_section_are_an_actual_smooth_spatial_curl_on_every_fixed_original_clock_slice_of_its_Ernst_room
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀z∈Ω,1+g z 0 0≠0) (τ:ℝ) (x:SpaceModel) (hx:restTimeWrittenSlice τ x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let σ:=restTimeWrittenSlice τ
    ∃V:CanonicalRotationPrimitive Ω U B,V.angle t (σ x)=w (σ x) ∧
      let α:SpatialOneSlots:=fun y i=>w (σ y) i.succ-V.angle t (σ y) i.succ
      (∀k:Ix3,ContDiffOn ℝ ∞ (fun y=>α y k) (σ ⁻¹' Ω)) ∧
      ∀y,σ y∈Ω→C (σ y)=spatialWrittenCurl α y:=by
  intro U t w C σ
  obtain ⟨V,matchPoint,curl,_,_,_,_⟩:=kn_actual_the_true_horizontal_gauge_at_each_one_event_is_realized_by_a_genuine_open_room_two_field_Einstein_Maxwell_solution_with_the_same_metric_and_both_fields_at_that_event_and_its_own_true_curvature Ω g Er Φ F B P (σ x) hx
  refine ⟨V,matchPoint,?_⟩
  intro α
  let r:=V.angle t
  have ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F B P safe).1
  have rs(i:Ix4):ContDiffOn ℝ ∞ (fun z=>r z i) Ω:=by
    change ContDiffOn ℝ ∞ (fun z=>realThetaBlendZero (Real.cos t)*V.zero z i+realThetaBlendHalf (Real.cos t)*V.half z i) Ω
    exact (contDiffOn_const.mul (V.zeroSmooth i)).add (contDiffOn_const.mul (V.halfSmooth i))
  have sd:ContDiff ℝ ∞ σ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  constructor
  · intro k
    exact ((ws k.succ).sub (rs k.succ)).comp sd.contDiffOn (fun _ h=>h)
  intro y hy
  have wo(i:Ix4):DifferentiableAt ℝ (fun z=>w z i) (σ y):=((ws i (σ y) hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have ro(i:Ix4):DifferentiableAt ℝ (fun z=>r z i) (σ y):=((rs i (σ y) hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have extR(i j:Ix3):realExteriorChart r (σ y) i.succ j.succ=(registeredPrimitiveTheta U B 0 (σ y) i.succ j.succ).re:=by
    have z:=congrArg (fun A:Two=>(A i.succ j.succ).re) (curl (σ y) hy)
    change (dOne (dChartOne (fun z=>realToComplexSlot (r z)) (σ y)) i.succ j.succ).re=_ at z
    rwa [actual_realEmb_exterior r (σ y) ro] at z
  have read(i j:Ix3):fderiv ℝ (fun q=>α q j) y (horizontalSpatialAxis i)=
      chartPartial (fun z=>w z j.succ) (σ y) i.succ-chartPartial (fun z=>r z j.succ) (σ y) i.succ:=by
    have hj:=((wo j.succ).hasFDerivAt.sub (ro j.succ).hasFDerivAt).comp y (rest_time_written_slice_hasFDerivAt τ y)
    change fderiv ℝ (((fun z:E=>w z j.succ)-(fun z:E=>r z j.succ)) ∘ σ) y (horizontalSpatialAxis i)=_
    rw [hj.fderiv,ContinuousLinearMap.comp_apply,actualHorizontal_axes_same_as_intrinsic]
    change ((fderiv ℝ (fun z=>w z j.succ) (σ y))-(fderiv ℝ (fun z=>r z j.succ) (σ y))) (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes];rfl
  funext i j
  change realExteriorChart w (σ y) i.succ j.succ-(registeredPrimitiveTheta U B 0 (σ y) i.succ j.succ).re=_
  rw [←extR];unfold spatialWrittenCurl
  rw [read,read];unfold realExteriorChart;ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_three_horizontal_curvature_slots_of_the_original_pre_cost_section_are_an_actual_smooth_spatial_curl_on_every_fixed_original_clock_slice_of_its_Ernst_room
