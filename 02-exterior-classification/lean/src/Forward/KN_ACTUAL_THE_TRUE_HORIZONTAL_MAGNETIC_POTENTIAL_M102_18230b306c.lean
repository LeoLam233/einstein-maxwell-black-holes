import TOD2_FORWARD_KN_ACTUAL_THE_INTRINSIC_DIVERGENCE_OF_THE_ACTUAL_ORIENTED_SPATIAL_TWO_FORM_DENSITY_ON_THE_ORIGINAL_CLOCK_SLICE_IS_THE_SPATIAL_SPACETIME_EXTERIOR_DERIVATIVE_DIVIDED_BY_THE_SAME_VOLUME_M97
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRE_COST_SECOND_MAXWELL_DUAL_IN_ITS_GENUINE_HORIZONTAL_SECTION_HAS_THE_THREE_CORRECTED_GAUSS_DENSITY_SOURC_H25A1C090BD_M100
import TOD2_FORWARD_KN_ACTUAL_BEFORE_CURVATURE_RIGIDITY_THE_ENTIRE_SECOND_COMPLEX_MAXWELL_FIELD_ON_THE_ORIGINAL_CANONICAL_HORIZONTAL_SECTION_HAS_SMOOTH_COMPONENTS_FROM_THE_ONE_GENUINE_OLD_ERNST_CHART_M96
import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryTransform StationaryRicci StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_electric_vector_of_the_second_original_horizontal_Maxwell_field_has_intrinsic_divergence_equal_to_the_same_curvature_applied_to_the_true_second_magnetic_potential_on_each_spacelike_native_section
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
      actualHorizontalIntrinsicDivergence h E₂ x=dot3 (c x) (actualNativeScalarAxisDifferential β x):=by
  intro U t w G Z C σ h ρ E₂ c β pos
  let y:=σ x
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B P y hx (safe y hx)
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F B P safe
  have sd:ContDiff ℝ ∞ σ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have sy(z:SpaceModel):(h z).transpose=h z:=by
    have S:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t (σ z)
    ext i j;exact congrArg (fun A:FourMatrix=>A i.succ j.succ) S
  have sy₄:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t y
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (conn y hx) (lor y hx) sy₄ pos).1
  have hg(i j:Ix3):DifferentiableAt ℝ (fun q=>h q i j) x:=by
    have gg:DifferentiableAt ℝ (fun z:E=>G z i.succ j.succ) y:=((gs i.succ j.succ y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change DifferentiableAt ℝ ((fun z:E=>G z i.succ j.succ)∘σ) x
    exact gg.comp x (sd.contDiffAt.differentiableAt (by simp))
  have ds:=kn_actual_the_original_second_horizontal_complex_electromagnetic_field_in_the_true_prescribed_native_gauge_is_smooth_at_every_regular_point_even_before_the_curvature_is_forced_to_vanish Ω g Er Φ F B P safe
  have zi(i j:Ix4):DifferentiableAt ℝ (fun z=>readImagTwo Z z i j) y:=Complex.imCLM.differentiableAt.comp y (((ds i j y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have dens:=kn_actual_on_every_true_clock_slice_the_intrinsic_divergence_of_the_coordinate_Hodge_vector_of_an_arbitrary_real_two_form_reads_its_literal_spatial_spacetime_exterior_slot_divided_by_the_same_positive_horizontal_metric_density h (readImagTwo Z) τ x hd hg (Eventually.of_forall sy) zi
  have field:=kn_actual_the_real_dual_part_of_the_original_second_transformed_field_has_the_exact_horizontal_Maxwell_source_from_the_same_true_curvature_and_its_own_time_column_at_every_regular_point Ω g Er Φ F B P safe y hx (0:Ix3) 1 2
  let a:=fun z=>manuscriptV₂ Er (sinAngle t) z/U z
  have o:=(kn_actual_the_prescribed_horizontal_fields_on_the_actual_same_section_immediately_have_both_correct_complex_potential_contractions_in_all_four_original_columns_without_any_assumption_of_zero_twist_or_spin Ω g Er Φ F B P y hx un).2
  have us:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have ad:DifferentiableAt ℝ a y:=by
    change DifferentiableAt ℝ (fun z=> -(sinAngle t)*(1-U z)/U z) y
    have d1:DifferentiableAt ℝ (fun _:E=>(1:ℂ)) y:=differentiableAt_const _
    have dn:DifferentiableAt ℝ (fun _:E=>(-(sinAngle t):ℂ)) y:=differentiableAt_const _
    have dval:=(dn.mul (d1.sub us)).mul (us.inv un)
    apply dval.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun z=>by
      change -(sinAngle t)*(1-U z)/U z= -(sinAngle t)*(1-U z)*(U z)⁻¹
      exact div_eq_mul_inv _ _)
  have im:=Complex.imCLM.differentiableAt.comp y ad
  have bval(i:Ix3):readImagTwo Z y 0 i.succ=actualNativeScalarAxisDifferential β x i:=by
    have row:Z y 0 i.succ=dSlot a y i.succ:=by simpa [iTwo,realToComplexSlot,stationTime,chartPotentialOne,Fin.sum_univ_succ] using congrFun o i.succ
    change (Z y 0 i.succ).im=normCutSpatialPartial β x i
    rw [row,←actual_im_chartPartial a y i.succ ad]
    exact (rest_actual_on_same_slice_spatial_derivative (fun z=>(a z).im) τ x im i).symm
  change actualHorizontalIntrinsicDivergence h E₂ x=exteriorDerivative (readImagTwo Z) y 1 2 3/ρ x at dens
  rw [dens]
  change exteriorDerivative (readImagTwo Z) y 1 2 3=C y 0 1*readImagTwo Z y 0 (2:Ix3).succ+C y 1 2*readImagTwo Z y 0 (0:Ix3).succ+C y 2 0*readImagTwo Z y 0 (1:Ix3).succ at field
  rw [field,bval,bval,bval]
  change (_+_+_)/ρ x=C y 1 2/ρ x*_+C y 2 0/ρ x*_+C y 0 1/ρ x*_
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_electric_vector_of_the_second_original_horizontal_Maxwell_field_has_intrinsic_divergence_equal_to_the_same_curvature_applied_to_the_true_second_magnetic_potential_on_each_spacelike_native_section
