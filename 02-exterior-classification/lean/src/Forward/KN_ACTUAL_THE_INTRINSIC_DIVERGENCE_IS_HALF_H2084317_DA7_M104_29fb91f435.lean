import TOD2_FORWARD_KN_ACTUAL_FROM_THE_ONE_ORIGINAL_ERNST_ROOM_THE_MEASURED_RECIPROCAL_DENSITY_HORIZONTAL_CURVATURE_HAS_ZERO_GENUINE_INTRINSIC_DIVERGENCE_WITHOUT_A_SEPARATE_CLOSEDNESS_OR_NORM_ASSUMPTION_M97
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_HORIZONTAL_MAXWELL_ELECTRIC_DIVERGENCE_IN_THE_ORIGINAL_SPATIAL_METRIC_IS_ITS_OWN_CURVATURE_VECTOR_APPLIED_TO_THE_GRADIENT_OF_THE_ACTUAL_SECOND_MAGNETIC_POTENTIAL_M102
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryTransform StationaryRicci StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_single_paired_electric_field_in_the_true_horizontal_metric_on_each_original_raw_Ernst_room_has_its_intrinsic_divergence_determined_by_its_own_magnetic_potential_and_curvature_before_any_zero_fee
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F B)
    (safe:∀y∈Ω,0<1+g y 0 0) (τ:ℝ) (x:SpaceModel) (hx:restTimeWrittenSlice τ x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let Z:=registeredAngleSecond U B (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let σ:=restTimeWrittenSlice τ
    let h:SpatialCov2:=fun y=>restMassPhysicalSpatialBlock G (σ y)
    let ρ:=actualHorizontalChartDensity h
    let E₂:=fun y=>horizontalCurvatureDensityRead (ρ y) (fun i j:Ix3=>readImagTwo Z (σ y) i.succ j.succ)
    let c:=fun y=>horizontalCurvatureDensityRead (ρ y) (C (σ y))
    let β:=fun y=>(manuscriptV₂ Er (sinAngle t) (σ y)/U (σ y)).im
    (∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (h x) u) →
      actualHorizontalIntrinsicDivergence h (fun y=>E₂ y-(β y/2) • c y) x=dot3 (c x) (actualNativeScalarAxisDifferential β x)/2:=by
  intro U t w G Z C σ h ρ E₂ c β pos
  let y:=σ x
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P y hx (safe y hx)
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
  have rd:DifferentiableAt ℝ ρ x:=(actualHorizontal_density_chart_partial h x 0 hd hg).1
  have rn:ρ x≠0:=(Real.sqrt_pos.mpr hd).ne'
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
    have d:DifferentiableAt ℝ (fun y=>(spatialWrittenCurl α y j k)/ρ y) x:=by
      have dval:=((rg j k).sub (rg k j)).mul (rd.inv rn)
      apply dval.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (fun _=>div_eq_mul_inv _ _)
    exact d.congr_of_eventuallyEq (same.mono (fun y h=>congrFun h i))
  have ds:=kn_actual_the_original_second_horizontal_complex_electromagnetic_field_in_the_true_prescribed_native_gauge_is_smooth_at_every_regular_point_even_before_the_curvature_is_forced_to_vanish Ω g Er Φ F B P safe
  have ed(i:Ix3):DifferentiableAt ℝ (fun v=>E₂ v i) x:=by
    let j:=horizontalCyclicFirst i
    let k:=horizontalCyclicSecond i
    have d:DifferentiableAt ℝ (fun z=>(Z z j.succ k.succ).im) y:=Complex.imCLM.differentiableAt.comp y (((ds j.succ k.succ y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp))
    have dsx:DifferentiableAt ℝ σ x:=sd.contDiffAt.differentiableAt (by simp)
    have dval:=(d.comp x dsx).mul (rd.inv rn)
    apply dval.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _=>div_eq_mul_inv _ _)
  let a:=fun z=>manuscriptV₂ Er (sinAngle t) z/U z
  have us:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have ad:DifferentiableAt ℝ a y:=by
    change DifferentiableAt ℝ (fun z=> -(sinAngle t)*(1-U z)/U z) y
    have d1:DifferentiableAt ℝ (fun _:E=>(1:ℂ)) y:=differentiableAt_const _
    have dn:DifferentiableAt ℝ (fun _:E=>(-(sinAngle t):ℂ)) y:=differentiableAt_const _
    have dval:=(dn.mul (d1.sub us)).mul (us.inv un)
    apply dval.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _=>div_eq_mul_inv _ _)
  have im:=Complex.imCLM.differentiableAt.comp y ad
  have dsx:DifferentiableAt ℝ σ x:=sd.contDiffAt.differentiableAt (by simp)
  have twoMaps:=im.comp x dsx
  have bd:DifferentiableAt ℝ β x:=twoMaps
  have DC:=kn_actual_the_intrinsic_divergence_of_the_true_horizontal_curvature_on_the_original_section_is_zero_at_every_spacelike_node_of_its_genuine_canonical_Ernst_room_before_any_rigidity_or_horizontal_integrability Ω g Er Φ F B P safe τ x hx pos
  have DE:=kn_actual_the_true_electric_vector_of_the_second_original_horizontal_Maxwell_field_has_intrinsic_divergence_equal_to_the_same_curvature_applied_to_the_true_second_magnetic_potential_on_each_spacelike_native_section Ω g Er Φ F B P safe τ x hx pos
  change actualHorizontalIntrinsicDivergence h c x=0 at DC
  change actualHorizontalIntrinsicDivergence h E₂ x=dot3 (c x) (actualNativeScalarAxisDifferential β x) at DE
  rw [actual_true_paired_EStar_divergence_reads_same_E_b_c h E₂ c β x ed cd bd,DC,DE]
  simp only [dot3];ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_paired_electric_field_in_the_true_horizontal_metric_on_each_original_raw_Ernst_room_has_its_intrinsic_divergence_determined_by_its_own_magnetic_potential_and_curvature_before_any_zero_fee
