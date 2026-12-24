import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_ROTATING_GAUSS_WINDOW_AND_ITS_MEASURED_MASS_GAP_ALREADY_PRODUCE_THE_NATIVE_CONE_HARMONIC_PDE_WITHOUT_AN_ASSUMED_ELECTRIC_RANK_OR_MAXWELL_ROW_M42
import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_SPATIAL_MOTS_CARTAN_ELECTROMAGNETIC_ROW_IS_THE_TRUE_SIGNED_HODGE_CROSS_PRODUCT_WITH_THE_SHIFT_AND_INVERSE_METRIC_M42
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_REAL_SOURCE_GRADIENTS_OF_THE_SAME_REDUCED_SECOND_ER_NST_POTENTIAL_ARE_THE_TIME_ROWS_OF_THE_TRUE_FIELD_AND_ITS_ORIENTED_HODGE_M42
import integration_tod3.RecoveryActualOriginalRotatingMaxwellCartanZeroInArbitraryChart

/-! Compute both entries of the physical stationary Maxwell equation.
The magnetic row is the derivative of the imaginary part of the original
reduced Ernst potential, not a separately registered axial covector. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_original_rotating_Gauss_window_supplies_both_native_Maxwell_equations_on_its_own_electric_logarithm_and_signed_imaginary_Ernst_part
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t d:ℝ) (q:SpaceModel):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    let σ:=restTimeWrittenSlice t
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let N:=fun z=>restMassTrueGraphLapse G (σ z)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
    let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
    let ψ:=fun z:SpaceModel=>(knActualOriginalReducedSecondPotential Er (σ z)).im
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
    σ q∈Ω →
    (∀z,σ z∈Ω→(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) ∧ 0<p (σ z)+N z ∧
      (p (σ z))^2-(N z)^2=d^2 ∧ DifferentiableAt ℝ N z) →
    actualRecoveryDensityLaplace h u q=0 ∧
      actualRecoveryLogDifferentialAxis ψ=ᶠ[𝓝 q](fun z=>actualHorizontalChartDensity h z •
        cross3 (actualRecoveryGradient h u z) (X z)) := by
  intro U D w W G A B p σ h N Ω₀ X u ψ cost hq old
  refine ⟨kn_actual_one_original_rotating_Gauss_window_with_its_true_lapse_and_mass_gap_forces_the_native_log_potential_harmonic Ω g Er Φ F H P b safe s sgn t d q cost hq old,?_⟩
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P b safe s sgn cost
  have fields:=kn_actual_the_original_rotating_Gauss_cost_on_native_nonradial_windows_forces_both_spatial_vanish_and_true_potential_derivative_of_the_closed_second_field Ω g Er Φ F H P b safe s sgn cost
  have room (z:SpaceModel) (hz:σ z∈Ω):∀ᶠ k in 𝓝 z,σ k∈Ω:=
    (rest_time_written_slice_hasFDerivAt t z).continuousAt.tendsto.eventually (P.ernst.isOpen.mem_nhds hz)
  filter_upwards [room q hq] with z hz
  obtain ⟨pos,plus,_,nd⟩:=old z hz
  obtain ⟨_,_,_,sk,sp,tem⟩:=fields (σ z) hz
  obtain ⟨conn,lor,sym,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe (σ z) hz pos
  have det:0<(h z).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (σ z) conn lor sym pos).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,np,_,_,_,_,_,_⟩:=cost (σ z) hz
  have npos:0<N z:=np
  have gap:∀ᶠ k in 𝓝 z,(p (σ k))^2-(N k)^2=d^2:=(room z hz).mono (fun k hk=>(old k hk).2.2.1)
  obtain ⟨pd,bd,phys⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F H P w ws (fun z _=>wt z) wc (σ z) hz
    (actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P _ hz (safe _ hz))
  have slice:HasFDerivAt σ restSpatialToSpaceTime z:=rest_time_written_slice_hasFDerivAt t z
  have dp:=kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity (p∘σ) N z d (pd.comp z slice.differentiableAt) nd npos plus gap
  have axes (i:Ix3):fderiv ℝ (p∘σ) z (endUnitAxis i)=fderiv ℝ p (σ z) (eAxis i.succ):=by
    rw [(pd.hasFDerivAt.comp z slice).fderiv]
    change fderiv ℝ p (σ z) (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes]
  have row (i:Ix3):readRealTwo B (σ z) 0 i.succ= -(N z)*fderiv ℝ u z (endUnitAxis i):=by
    rw [tem,←axes,show fderiv ℝ (p∘σ) z (endUnitAxis i)=N z*fderiv ℝ u z (endUnitAxis i) from dp _]
    ring
  have rg:=kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (σ z) conn lor sym pos
  have rb:readRealTwo B (σ z)=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i)):=by
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
    · change readRealTwo B (σ z) 0 0=0
      linarith only [sk 0 0]
    · exact row k
    · rw [sk,row];rfl
    · exact sp l k
  have btrace (i:Ix3):fderiv ℝ ψ z (endUnitAxis i)=physicalPointDual (G (σ z)) (readRealTwo B (σ z)) 1 0 i.succ:=by
    let b₀:=fun a:E=>(knActualOriginalReducedSecondPotential Er a).im
    have dd:HasFDerivAt ψ ((fderiv ℝ b₀ (σ z)).comp restSpatialToSpaceTime) z:=bd.hasFDerivAt.comp z slice
    rw [dd.fderiv]
    change fderiv ℝ b₀ (σ z) (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes]
    exact (phys i.succ).2.symm
  funext i
  change fderiv ℝ ψ z (endUnitAxis i)=Real.sqrt (h z).det*cross3 ((h z)⁻¹ *ᵥ (fun k=>fderiv ℝ u z (endUnitAxis k))) (X z) i
  rw [btrace,rg,rb]
  exact kn_actual_the_genuine_shifted_electric_wedge_pays_exactly_the_full_oriented_Cartan_cross_read_at_every_native_point (N z) (h z) _ (X z) npos det i

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_rotating_Gauss_window_supplies_both_native_Maxwell_equations_on_its_own_electric_logarithm_and_signed_imaginary_Ernst_part
