import TOD2_FORWARD_KN_ACTUAL_THE_TWO_REAL_SOURCE_GRADIENTS_OF_THE_SAME_REDUCED_SECOND_ER_NST_POTENTIAL_ARE_THE_TIME_ROWS_OF_THE_TRUE_FIELD_AND_ITS_ORIENTED_HODGE_M42
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CLOSED_COMPLEX_SECOND_MAXWELL_AND_THE_TRUE_ROTATING_ADM_SLICE_FORCE_THE_CONE_LOG_POTENTIAL_HARMONIC_BEFORE_POLAR_DEVELOPMENT_M40
import TOD2_FORWARD_KN_ACTUAL_THE_COVARIANT_CARTAN_SCALAR_OF_THE_GENUINE_SPATIAL_SHIFT_HAS_ZERO_DIFFERENTIAL_FROM_THE_ORIGINAL_PAIRED_FRAME_ALONE_WITHOUT_KILLING_HARMONIC_OR_MAGNETIC_INPUT_M45
import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_HORIZONTAL_SLICE_OWNS_AT_EVERY_EVENT_A_REAL_SMOOTH_LOCAL_TWO_FIELD_ELECTROVAC_GAUGE_WITH_THE_SAME_METRIC_AND_BOTH_FULL_FIELDS_AND_ALL_FOUR_POTENTIAL_ROWS_M92
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
import integration_tod3.RecoveryActualLocalHessianHarmonicTrace

/-! On the very same primitive, the complex Maxwell closure supplies the
spatial harmonic equation for u=log(p+N) with arbitrary shift. Its other
temporal Hodge row and the first Killing jet then force d(Xu)=0. No sphere,
zero Hessian, chosen axis or preassigned drift is used. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux
  StationaryRotation StationaryTransform StationaryRicci StationaryPrimitive ChartCovariance KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_closed_second_Maxwell_field_and_the_original_Killing_shift_on_the_true_primitive_force_harmonicity_and_zero_Cartan_drift_differential_before_any_parallelism_or_round_development
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (t d:ℝ) (x:SpaceModel):
    let U:=originalU Er
    let W:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let B:=registeredAngleSecond U K W (Real.pi/2)
    let v:=restTimeWrittenSlice t
    let V:=knActualOriginalReducedSecondPotential Er
    let p:=fun z:E=> -(V z).re
    let b:=fun z:SpaceModel=>(V (v z)).im
    let O:=v ⁻¹' Ω
    let h:=fun z=>restMassPhysicalSpatialBlock G (v z)
    let N:=fun z=>restMassTrueGraphLapse G (v z)
    let u:=fun z:SpaceModel=>Real.log (p (v z)+N z)
    let ξ:=fun (z:SpaceModel)(i:Ix3)=>G (v z) 0 i.succ
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (v z)).ofLp
    (∀z∈O,∀w:Tangent,w≠0→0<spinPhysicalQuadratic (h z) w) →
    (∀z∈O,0<p (v z)+N z ∧ (p (v z))^2-(N z)^2=d^2) →
    (∀z∈O,∀i j:Ix3,readRealTwo B (v z) i.succ j.succ=0) → x∈O →
    (∀i,ContDiffOn ℝ ∞ (fun y=>W 0 y i) Ω) →
    (∀z∈Ω,W 0 z 0=1-registeredAngleD U (Real.pi/2) z) →
    (∀z∈Ω,dOne (dChartOne (fun y=>realToComplexSlot (W 0 y)) z)=registeredPrimitiveTheta U K 0 z) →
    actualRecoveryCovectorJet h ξ x+(actualRecoveryCovectorJet h ξ x).transpose=0 →
      actualRecoveryDensityLaplace h u x=0 ∧
      (actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 x](fun z=>actualHorizontalChartDensity h z • cross3 (actualRecoveryGradient h u z) (X z))) ∧
      HasFDerivAt (actualRecoveryAxialElectricRead u X) (0:SpaceModel→L[ℝ]ℝ) x:=by
  intro U W G B v V p b O h N u ξ X pos gap spatial hx ws wt wc kill
  obtain ⟨op,ns,us,bs,hs,ps,sy,raise⟩:=kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω g Er Φ F K P safe t pos (fun z hz=>(gap z hz).1)
  have pieces(z:SpaceModel)(hz:z∈O):
      0<N z ∧ 0<(h z).det ∧ IsWrittenSelfDual G B (v z) ∧
      G (v z)=(knActualUnitDetADMShear (X z)).transpose*actualRecoveryStaticBlock ((N z)^2) (h z)*knActualUnitDetADMShear (X z) ∧
      readRealTwo B (v z)=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i)) ∧
      actualRecoveryLogDifferentialAxis b z=actualHorizontalChartDensity h z • cross3 (actualRecoveryGradient h u z) (X z):=by
    obtain ⟨conn,lor,sym,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F K P safe (v z) hz (pos z hz)
    have det:0<(h z).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (v z) conn lor sym (pos z hz)).1
    have np:0<N z:=(rest_mass_true_graph_normal_really_future_and_unit G (v z) conn lor det).1
    have un:U (v z)≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P _ hz (safe _ hz)
    obtain ⟨_,_,dual,_,skB⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F K P (W 0) ws wt wc (v z) hz un
    have sk(i j:Ix4):readRealTwo B (v z) i j= -readRealTwo B (v z) j i:=by
      simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (skB i j)
    obtain ⟨pd,bd,phys⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F K P (W 0) ws wt wc (v z) hz un
    have sl:HasFDerivAt v restSpatialToSpaceTime z:=rest_time_written_slice_hasFDerivAt t z
    have du:=kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity (p∘v) N z d (pd.comp z sl.differentiableAt) ((ns.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)) np (gap z hz).1 ((op.eventually_mem hz).mono (fun w hw=>(gap w hw).2))
    have axes(i:Ix3):fderiv ℝ (p∘v) z (endUnitAxis i)=fderiv ℝ p (v z) (eAxis i.succ):=by
      rw [(pd.hasFDerivAt.comp z sl).fderiv]
      change fderiv ℝ p (v z) (restSpatialToSpaceTime (endUnitAxis i))=_
      rw [rest_spatial_to_true_axes]
    have row(i:Ix3):readRealTwo B (v z) 0 i.succ= -(N z)*fderiv ℝ u z (endUnitAxis i):=by
      rw [(phys i.succ).1,←axes,show fderiv ℝ (p∘v) z (endUnitAxis i)=N z*fderiv ℝ u z (endUnitAxis i) from du _]
      ring
    have rg:=kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (v z) conn lor sym (pos z hz)
    have rb:readRealTwo B (v z)=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i)):=by
      ext i j
      refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
      · change readRealTwo B (v z) 0 0=0
        linarith only [sk 0 0]
      · exact row k
      · rw [sk,row];rfl
      · exact spatial z hz l k
    have tr(i:Ix3):fderiv ℝ b z (endUnitAxis i)=physicalPointDual (G (v z)) (readRealTwo B (v z)) 1 0 i.succ:=by
      let β:=fun y:E=>(V y).im
      have dd:HasFDerivAt b ((fderiv ℝ β (v z)).comp restSpatialToSpaceTime) z:=bd.hasFDerivAt.comp z sl
      rw [dd.fderiv]
      change fderiv ℝ β (v z) (restSpatialToSpaceTime (endUnitAxis i))=_
      rw [rest_spatial_to_true_axes]
      exact (phys i.succ).2.symm
    refine ⟨np,det,dual,rg,rb,?_⟩
    funext i
    change fderiv ℝ b z (endUnitAxis i)=Real.sqrt (h z).det*cross3 ((h z)⁻¹ *ᵥ (fun k=>fderiv ℝ u z (endUnitAxis k))) (X z) i
    rw [tr,rg,rb]
    exact kn_actual_the_genuine_shifted_electric_wedge_pays_exactly_the_full_oriented_Cartan_cross_read_at_every_native_point (N z) (h z) _ (X z) np det i
  have mx:actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 x](fun z=>actualHorizontalChartDensity h z • cross3 (actualRecoveryGradient h u z) (X z)):=
    (op.eventually_mem hx).mono (fun z hz=>(pieces z hz).2.2.2.2.2)
  have un:U (v x)≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P _ hx (safe _ hx)
  obtain ⟨bd,bc⟩:=actual_recovery_the_complex_second_field_on_the_prescribed_original_primitive_is_differentiable_and_closed_as_a_single_twoform Ω g Er Φ F K P (W 0) ws wt wc (v x) hx un
  have harm:actualRecoveryDensityLaplace h u x=0:=by
    apply kn_actual_the_true_spatial_Maxwell_equation_for_arbitrary_original_ADM_shift_and_lapse_forces_the_original_electric_log_potential_harmonic G B h u N X t x bd bc
    filter_upwards [op.eventually_mem hx] with z hz
    obtain ⟨n,dn,self,gram,wedge,_⟩:=pieces z hz
    exact ⟨n,dn,self,gram,wedge⟩
  have signed:actualRecoveryLogDifferentialAxis b=ᶠ[𝓝 x](fun z=>(1*actualHorizontalChartDensity h z) • cross3 (actualRecoveryGradient h u z) (actualNativeRaiseCovector h ξ z)):=by
    filter_upwards [mx,op.eventually_mem hx] with z mr zr
    have nom:actualNativeRaiseCovector h ξ z=X z:=raise zr
    simpa only [one_mul,nom] using mr
  have c:=actual_recovery_rotating_same_physical_axial_electric_has_zero_original_derivative O op h ξ u b 1 one_ne_zero hs us bs ps sy pos x hx kill harm signed
  refine ⟨harm,mx,c.congr_of_eventuallyEq ?_⟩
  filter_upwards [op.eventually_mem hx] with z hz
  unfold actualRecoveryAxialElectricRead
  rw [show actualNativeRaiseCovector h ξ z=X z from raise hz]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_closed_second_Maxwell_field_and_the_original_Killing_shift_on_the_true_primitive_force_harmonicity_and_zero_Cartan_drift_differential_before_any_parallelism_or_round_development
