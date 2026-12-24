import integration_tod3.SpinActualDistinguishedCylinderLogSlabsHaveTrueUniformVolume
import integration_tod3.RecoveryActualFlatPatchFromOriginalImprovedSpinGerm

/-! The spin cutoff uses the true proper distance scale log|y|.
Its physical gradient is computed using the very same original
metric inverse. No bound on a separately chosen radial derivative
or a frame at infinity is introduced. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter MeasureTheory Matrix Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_spin_distinguished_true_log_radius_has_native_cartesian_derivative
    (y:SpaceModel) (yn:y≠0) (i:Ix3) :
    normCutSpatialPartial (fun z:SpaceModel=>Real.log ‖z‖) y i=(‖y‖^2)⁻¹*y i := by
  have r0 := norm_pos_iff.mpr yn
  have sq := (hasFDerivAt_id y).norm_sq
  have log := ((Real.hasDerivAt_log (pow_ne_zero 2 r0.ne')).comp_hasFDerivAt y sq).const_mul ((1:ℝ)/2)
  have eq : (fun z:SpaceModel=>Real.log ‖z‖)=(fun z:SpaceModel=>(1:ℝ)/2*Real.log (‖z‖^2)) := by
    funext z;rw [Real.log_pow];push_cast;ring
  have inn : inner ℝ y (endUnitAxis i)=y i := by
    rw [real_inner_comm,endUnitAxis_basis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    simp
  change HasFDerivAt (𝕜:=ℝ) (fun z:SpaceModel=>(1:ℝ)/2*Real.log (‖z‖^2)) _ y at log
  rw [normCutSpatialPartial,eq,log.fderiv]
  simp [smul_eq_mul,innerSL_apply_apply,inn]
  ring

theorem actual_spin_log_height_true_frame_gradient_from_original_scaled_metric
    (h : SpatialCov2)
    (sc : ∀x:ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 1))
    (R:ℝ) (sy:∀y:SpaceModel,R≤‖y‖→∀i j,h y i j=h y j i)
    (po:∀y:SpaceModel,R≤‖y‖→∀v:V3,v≠0→0<spinPhysicalQuadratic (h y) v) :
    ∃S:ℝ,R≤S ∧ ∀y:SpaceModel,S≤‖y‖→
      sq3 ((actualSpinFrame (h y)).transpose.mulVec (fun i=>normCutSpatialPartial (fun z:SpaceModel=>Real.log ‖z‖) y i))≤18 := by
  obtain ⟨U,ctl⟩ := actual_outer_uniform_exterior_from_all_true_moving_spheres
    (fun y=>∀i j,|((‖y‖^2 • h y)⁻¹) i j|≤2)
    (fun x rad=>by
      have inv := actual_outer_scaled_matrix_identity_controls_all_real_slots _
        (actual_spin_outer_scaled_inverse_tends_identity _ (sc x rad))
      filter_upwards [rad,inv] with r hr hr'
      rwa [hr]) (endUnitAxis 0) (EMClassification.Tod3.Recovery.actual_recovery_end_axis_norm 0)
  let S := max R (max 1 U)
  refine ⟨S,le_max_left ..,?_⟩
  intro y hy
  have Rw : R≤‖y‖ := (le_max_left R _).trans hy
  have Uw : U≤‖y‖ := (le_max_right (1:ℝ) U).trans ((le_max_right R _).trans hy)
  have iw : 0<‖y‖ := zero_lt_one.trans_le ((le_max_left (1:ℝ) U).trans ((le_max_right R _).trans hy))
  let d := fun i:Ix3=>normCutSpatialPartial (fun z:SpaceModel=>Real.log ‖z‖) y i
  have sh :=sy y Rw
  have ph :=po y Rw
  have dh := actual_native_spin_h_det_unit (h y) sh ph
  have frame := actual_spin_outer_normalized_native_covector_same_scaled_metric (h y) d ‖y‖ 1 iw.ne' dh sh ph
  simp only [inv_one,one_smul,div_one] at frame
  have slots (i:Ix3) : |(‖y‖ • d) i|≤1 := by
    change |‖y‖*normCutSpatialPartial (fun z:SpaceModel=>Real.log ‖z‖) y i|≤1
    rw [actual_spin_distinguished_true_log_radius_has_native_cartesian_derivative y (norm_pos_iff.mp iw)]
    rw [show ‖y‖*((‖y‖^2)⁻¹*y i)=y i/‖y‖ by field_simp]
    rw [abs_div,abs_of_pos iw]
    exact (div_le_one iw).mpr (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i)
  have bound := actual_spin_outer_bounded_cartesian_physical_quadratic ((‖y‖^2 • h y)⁻¹) (‖y‖ • d) 2 1 (by norm_num) (by norm_num) (ctl y Uw) slots
  rw [frame]
  exact (le_abs_self _).trans (bound.trans_eq (by norm_num))

#print axioms actual_spin_distinguished_true_log_radius_has_native_cartesian_derivative
#print axioms actual_spin_log_height_true_frame_gradient_from_original_scaled_metric
end
end EMClassification.Tod3.SpinEnd