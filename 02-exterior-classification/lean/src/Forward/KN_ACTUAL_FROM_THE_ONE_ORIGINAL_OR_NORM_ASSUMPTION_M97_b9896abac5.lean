import TOD2_FORWARD_KN_ACTUAL_THE_REAL_HORIZONTAL_CURVATURE_ON_EVERY_TRUE_SPATIAL_SECTION_IS_THE_EXTERIOR_DIFFERENTIAL_OF_THE_RESTRICTION_OF_ITS_POINT_MATCHED_REAL_BASIC_GAUGE_DIFFERENCE_M96
import TOD2_FORWARD_KN_ACTUAL_THE_ORIENTED_CURL_READ_BY_THE_PREFERRED_POSITIVE_SPIN_FRAME_IS_THE_NATIVE_REAL_SPATIAL_CURVATURE_DENSITY_OF_THE_SAME_HORIZONTAL_SECTION_WITHOUT_A_TRIVALIZATION_INPUT_M94
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryTransform StationaryRicci StationaryRotation StationaryPrimitive KNConverse Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_intrinsic_divergence_of_the_true_horizontal_curvature_on_the_original_section_is_zero_at_every_spacelike_node_of_its_genuine_canonical_Ernst_room_before_any_rigidity_or_horizontal_integrability
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀z∈Ω,0<1+g z 0 0) (τ:ℝ) (x:SpaceModel) (hx:restTimeWrittenSlice τ x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let σ:=restTimeWrittenSlice τ
    let h:SpatialCov2:=fun y=>restMassPhysicalSpatialBlock G (σ y)
    let c:=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h y) (C (σ y))
    (∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (h x) u) →
    actualHorizontalIntrinsicDivergence h c x=0:=by
  intro U t w G C σ h c pos
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F B P safe
  have sd:ContDiff ℝ ∞ σ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have room:IsOpen (σ ⁻¹' Ω):=P.ernst.isOpen.preimage sd.continuous
  have here:x∈σ ⁻¹' Ω:=hx
  have sym(y:SpaceModel):(h y).transpose=h y:=by
    have S:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t (σ y)
    ext i j;exact congrArg (fun A:FourMatrix=>A i.succ j.succ) S
  have s0:=(actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t (σ x))
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (σ x) (conn (σ x) hx) (lor (σ x) hx) s0 pos).1
  have hg(i j:Ix3):DifferentiableAt ℝ (fun q=>h q i j) x:=
    (((gs i.succ j.succ (σ x) hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).comp x sd.contDiffAt).differentiableAt (by simp)
  let ρ:=actualHorizontalChartDensity h
  have rd:DifferentiableAt ℝ ρ x:=(actualHorizontal_density_chart_partial h x 0 hd hg).1
  have rn:ρ x≠0:=(Real.sqrt_pos.mpr hd).ne'
  have near:∀ᶠ y in 𝓝 x,ρ y≠0:=rd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds rn)
  obtain ⟨V,_,as,rep⟩:=kn_actual_the_true_three_horizontal_curvature_slots_of_the_original_pre_cost_section_are_an_actual_smooth_spatial_curl_on_every_fixed_original_clock_slice_of_its_Ernst_room Ω g Er Φ F B P (fun z hz=>(safe z hz).ne') τ x hx
  let α:SpatialOneSlots:=fun y i=>w (σ y) i.succ-V.angle t (σ y) i.succ
  have ag(i:Ix3):ContDiffAt ℝ (1+1) (fun y=>α y i) x:=((as i x here).contDiffAt (room.mem_nhds here)).of_le (by simp)
  have same:c=ᶠ[𝓝 x] actualHorizontalCurvatureVector ρ α:=by
    filter_upwards [room.mem_nhds here] with y hy
    exact congrArg (horizontalCurvatureDensityRead (ρ y)) (rep y hy)
  have rg(i j:Ix3):DifferentiableAt ℝ (fun y=>fderiv ℝ (fun q=>α q j) y (horizontalSpatialAxis i)) x:=
    ((ag j).fderiv_right (m:=1) (by simp)).differentiableAt (by decide) |>.clm_apply (differentiableAt_const _)
  have cd(i:Ix3):DifferentiableAt ℝ (fun y=>c y i) x:=by
    let j:=horizontalCyclicFirst i
    let k:=horizontalCyclicSecond i
    have d₀:DifferentiableAt ℝ (fun y=>spatialWrittenCurl α y j k) x:=(rg j k).sub (rg k j)
    have d:DifferentiableAt ℝ (fun y=>(spatialWrittenCurl α y j k)/ρ y) x:=by
      apply (d₀.mul (rd.inv rn)).congr_of_eventuallyEq
      exact Eventually.of_forall (fun y=>show spatialWrittenCurl α y j k/ρ y=spatialWrittenCurl α y j k*(ρ y)⁻¹ from div_eq_mul_inv _ _)
    exact d.congr_of_eventuallyEq (same.mono (fun y h=>congrFun h i))
  exact actual_horizontal_curvature_true_intrinsic_divergence_zero h α x c hd hg (Eventually.of_forall sym) near cd ag same

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_intrinsic_divergence_of_the_true_horizontal_curvature_on_the_original_section_is_zero_at_every_spacelike_node_of_its_genuine_canonical_Ernst_room_before_any_rigidity_or_horizontal_integrability
