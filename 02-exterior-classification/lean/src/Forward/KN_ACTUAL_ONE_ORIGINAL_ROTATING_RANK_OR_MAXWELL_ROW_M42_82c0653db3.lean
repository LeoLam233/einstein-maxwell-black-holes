import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40
import TOD2_FORWARD_KN_ACTUAL_A_CONSTANT_MEASURED_MASS_GAP_ON_THE_TRUE_POSITIVE_BRANCH_IDENTIFIES_EVERY_SPATIAL_DP_WITH_N_DLOG_P_PLUS_N_WITHOUT_A_SEPARATE_ELECTRIC_GRADIENT_M42
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_METRIC_IS_THE_UNIT_DETERMINANT_SHEAR_OF_ITS_OWN_MEASURED_LAPSE_AND_SPATIAL_BLOCK_ON_EVERY_ROTATING_WINDOW_M40
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CLOSED_COMPLEX_SECOND_MAXWELL_AND_THE_TRUE_ROTATING_ADM_SLICE_FORCE_THE_CONE_LOG_POTENTIAL_HARMONIC_BEFORE_POLAR_DEVELOPMENT_M40
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRESCRIBED_PRIMITIVE_IS_MINUS_D_TIMES_THE_COVARIANT_SHIFT_ON_THE_TRUE_ROTATING_SECTION_WITH_NO_METRIC_CONNECTION_OR_FORM_INPUT_M39

/-! The measured original complex Maxwell field, computed canonical
gauge and genuine moving ADM geometry give the harmonicity used by
the rotating cone. Neither Maxwell time rows, source metric model,
curvature equation nor an electric-gradient registration are inputs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_original_rotating_Gauss_window_with_its_true_lapse_and_mass_gap_forces_the_native_log_potential_harmonic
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
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
    σ q∈Ω →
    (∀z,σ z∈Ω→(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) ∧ 0<p (σ z)+N z ∧
      (p (σ z))^2-(N z)^2=d^2 ∧ DifferentiableAt ℝ N z) →
    actualRecoveryDensityLaplace h (fun z=>Real.log (p (σ z)+N z)) q=0 := by
  intro U D w W G A B p σ h N Ω₀ cost hq old
  let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (σ z)).ofLp
  let u:=fun z:SpaceModel=>Real.log (p (σ z)+N z)
  have fields:=kn_actual_the_original_rotating_Gauss_cost_on_native_nonradial_windows_forces_both_spatial_vanish_and_true_potential_derivative_of_the_closed_second_field Ω g Er Φ F H P b safe s sgn cost
  obtain ⟨_,bd,bc,_,_,_⟩:=fields (σ q) hq
  apply kn_actual_the_true_spatial_Maxwell_equation_for_arbitrary_original_ADM_shift_and_lapse_forces_the_original_electric_log_potential_harmonic G B h u N X t q bd bc
  have room (z:SpaceModel) (hz:σ z∈Ω):∀ᶠ k in 𝓝 z,σ k∈Ω:=
    (rest_time_written_slice_hasFDerivAt t z).continuousAt.tendsto.eventually (P.ernst.isOpen.mem_nhds hz)
  filter_upwards [room q hq] with z hz
  obtain ⟨pos,plus,_,nd⟩:=old z hz
  obtain ⟨dual,_,_,sk,sp,tem⟩:=fields (σ z) hz
  obtain ⟨conn,lor,sym,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe (σ z) hz pos
  have det:0<(h z).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (σ z) conn lor sym pos).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,np,_,_,_,_,_,_⟩:=cost (σ z) hz
  have npos:0<N z:=np
  have gap:∀ᶠ k in 𝓝 z,(p (σ k))^2-(N k)^2=d^2:=(room z hz).mono (fun k hk=>(old k hk).2.2.1)
  let V:=knActualOriginalReducedSecondPotential Er
  have un:U (σ z)≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P _ hz (safe _ hz)
  have ed:DifferentiableAt ℝ Er (σ z):=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have ud:DifferentiableAt ℝ U (σ z):=by change DifferentiableAt ℝ (fun k=>(1-Er k)/2) (σ z);fun_prop
  have vd:DifferentiableAt ℝ V (σ z):=by
    have eq:V=(fun k=> -(1-U k)/U k):=by
      funext k
      change -(sinAngle (Real.pi/2))*(1-U k)/chiAngle (U k) (Real.pi/2)=_
      rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    rw [eq]
    have f:DifferentiableAt ℂ (fun k:ℂ=> -(1-k)/k) (U (σ z)):=by fun_prop (disch := assumption)
    exact (f.restrictScalars ℝ).comp (σ z) ud
  have pd:DifferentiableAt ℝ p (σ z):=(Complex.reCLM.differentiableAt.comp (σ z) vd).neg
  have slice:HasFDerivAt σ restSpatialToSpaceTime z:=rest_time_written_slice_hasFDerivAt t z
  have dp:=kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity (p∘σ) N z d (pd.comp z slice.differentiableAt) nd npos plus gap
  have axes (i:Ix3):fderiv ℝ (p∘σ) z (endUnitAxis i)=fderiv ℝ p (σ z) (eAxis i.succ):=by
    rw [(pd.hasFDerivAt.comp z slice).fderiv]
    change fderiv ℝ p (σ z) (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes]
  have row (i:Ix3):readRealTwo B (σ z) 0 i.succ= -(N z)*fderiv ℝ u z (endUnitAxis i):=by
    rw [tem,←axes,show fderiv ℝ (p∘σ) z (endUnitAxis i)=N z*fderiv ℝ u z (endUnitAxis i) from dp _]
    ring
  refine ⟨npos,det,dual,kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (σ z) conn lor sym pos,?_⟩
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
  · change readRealTwo B (σ z) 0 0=0
    linarith only [sk 0 0]
  · exact row k
  · rw [sk,row];rfl
  · exact sp l k

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_rotating_Gauss_window_with_its_true_lapse_and_mass_gap_forces_the_native_log_potential_harmonic
