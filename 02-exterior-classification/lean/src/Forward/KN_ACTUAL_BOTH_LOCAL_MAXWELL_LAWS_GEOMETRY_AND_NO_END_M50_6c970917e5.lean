import TOD2_FORWARD_KN_ACTUAL_THE_ONE_MEASURED_ROTATING_GAUSS_FRAME_ALONE_IDENTIFIES_THE_TRUE_ELECTRIC_AND_LAPSE_GRADIENTS_WITH_THE_LOCAL_LOGARITHM_BEFORE_ANY_END_OR_GLOBAL_MASS_GAP_M49
import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_GAUSS_WINDOW_SUPPLIES_BOTH_NATIVE_MAXWELL_ROWS_HARMONIC_ELECTRIC_POTENTIAL_AND_ORIENTED_MAGNETIC_CARTAN_ROW_ON_THE_SAME_GERM_M42

/-! The physical Maxwell harmonicity and the oriented curl on the
original section, without knowing the constant p²-N², its sign, a circle
action, or any inner or outer end. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
local notation "E" => SpaceTimeModel

theorem kn_actual_both_original_native_Maxwell_equations_are_local_consequences_of_one_fully_measured_spacelike_window_before_either_end_is_known
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t:ℝ) (q:SpaceModel):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun y:E=> -(knActualOriginalReducedSecondPotential Er y).re
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    let b:=fun z:SpaceModel=>(V₂ (σ z)).im
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z) →
    σ q∈Ω →
    (∀ᶠ z in 𝓝 q,(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) ∧ p (σ z)+N z≠0) →
    actualRecoveryDensityLaplace h u q=0 ∧
      (actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 q](fun z=>actualHorizontalChartDensity h z • cross3 (actualRecoveryGradient h u z) (X z))) ∧
      ∀ᶠ z in 𝓝 q,let y:=σ z
        let J:=knActualUnitDetADMShear (X z)
        0<N z ∧ 0<(h z).det ∧ IsWrittenSelfDual G B y ∧ G y=J.transpose*actualRecoveryStaticBlock ((N z)^2) (h z)*J ∧
          readRealTwo B y=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i)):=by
  intro U D w W G A B p σ h N Ω₀ X u V₁ V₂ b cost hq good
  have raw (z:E) (hz:z∈Ω):knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (V₂ z).im z:=
    (kn_actual_the_original_zero_Gauss_frame_forces_its_native_shape_to_vanish_and_pays_all_the_canonical_source_fields G (readRealTwo A) (readRealTwo B) Ω₀ s V₁ V₂ z (cost z hz)).1
  have fields:=kn_actual_the_original_rotating_Gauss_cost_on_native_nonradial_windows_forces_both_spatial_vanish_and_true_potential_derivative_of_the_closed_second_field Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn raw
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P (fun z=>(V₂ z).im) safe s sgn raw
  have room:∀ᶠ z in 𝓝 q,σ z∈Ω:=(rest_time_written_slice_hasFDerivAt t q).continuousAt.tendsto.eventually (P.ernst.isOpen.mem_nhds hq)
  have reg:∀ᶠ z in 𝓝 q,let y:=σ z
      let J:=knActualUnitDetADMShear (X z)
      0<N z ∧ 0<(h z).det ∧ IsWrittenSelfDual G B y ∧ G y=J.transpose*actualRecoveryStaticBlock ((N z)^2) (h z)*J ∧
      readRealTwo B y=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i)):=by
    filter_upwards [good,room] with z hg hz
    obtain ⟨du,grad⟩:=kn_actual_the_genuine_fully_measured_chart_pays_both_scalar_log_gradients_on_each_spacelike_native_window_before_any_global_mass_gap_or_inner_end Ω g Er Φ F H P safe s sgn (σ z) hz cost hg.1 hg.2
    let u₀:=fun k:E=>Real.log (p k+restMassTrueGraphLapse G k)
    have d₀:DifferentiableAt ℝ u₀ (σ z):=du
    have rd:HasFDerivAt u ((fderiv ℝ u₀ (σ z)).comp restSpatialToSpaceTime) z:=
      d₀.hasFDerivAt.comp z (rest_time_written_slice_hasFDerivAt t z)
    have ax (i:Ix3):fderiv ℝ u z (endUnitAxis i)=chartPartial u₀ (σ z) i.succ:=by
      rw [rd.fderiv]
      change fderiv ℝ u₀ (σ z) (restSpatialToSpaceTime (endUnitAxis i))=_
      rw [rest_spatial_to_true_axes]
      rfl
    obtain ⟨dual,_,_,sk,sp,tem⟩:=fields (σ z) hz
    obtain ⟨conn,lor,sym,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe (σ z) hz hg.1
    have det:0<(h z).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (σ z) conn lor sym hg.1).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,np,_,_,_,_,_,_⟩:=raw (σ z) hz
    refine ⟨np,det,dual,kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (σ z) conn lor sym hg.1,?_⟩
    have row (i:Ix3):readRealTwo B (σ z) 0 i.succ= -(N z)*fderiv ℝ u z (endUnitAxis i):=by
      rw [tem,ax i]
      change -chartPartial p (σ z) i.succ= -(N z)*chartPartial u₀ (σ z) i.succ
      rw [(grad i).1]
      ring
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
    · change readRealTwo B (σ z) 0 0=0
      linarith only [sk 0 0]
    · exact row k
    · rw [sk,row];rfl
    · exact sp l k
  obtain ⟨_,bd,bc,_,_,_⟩:=fields (σ q) hq
  refine ⟨kn_actual_the_true_spatial_Maxwell_equation_for_arbitrary_original_ADM_shift_and_lapse_forces_the_original_electric_log_potential_harmonic G B h u N X t q bd bc reg,?_,reg⟩
  filter_upwards [reg,room] with z hr hz
  obtain ⟨np,det,_,rg,rb⟩:=hr
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P (σ z) hz (safe _ hz)
  obtain ⟨_,bi,phys⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F H P w ws (fun z _=>wt z) wc (σ z) hz un
  funext i
  have dd:HasFDerivAt b ((fderiv ℝ (fun z:E=>(V₂ z).im) (σ z)).comp restSpatialToSpaceTime) z:=
    bi.hasFDerivAt.comp z (rest_time_written_slice_hasFDerivAt t z)
  have read:fderiv ℝ b z (endUnitAxis i)=physicalPointDual (G (σ z)) (readRealTwo B (σ z)) 1 0 i.succ:=by
    rw [dd.fderiv]
    change fderiv ℝ (fun z:E=>(V₂ z).im) (σ z) (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes]
    exact (phys i.succ).2.symm
  change fderiv ℝ b z (endUnitAxis i)=Real.sqrt (h z).det*cross3 ((h z)⁻¹ *ᵥ (fun k=>fderiv ℝ u z (endUnitAxis k))) (X z) i
  rw [read,rg,rb]
  exact kn_actual_the_genuine_shifted_electric_wedge_pays_exactly_the_full_oriented_Cartan_cross_read_at_every_native_point (N z) (h z) _ (X z) np det i

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_both_original_native_Maxwell_equations_are_local_consequences_of_one_fully_measured_spacelike_window_before_either_end_is_known
