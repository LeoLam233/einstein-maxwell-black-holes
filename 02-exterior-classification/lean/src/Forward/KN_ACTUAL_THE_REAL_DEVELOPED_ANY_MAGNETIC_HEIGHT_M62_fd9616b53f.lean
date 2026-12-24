import TOD2_FORWARD_KN_ACTUAL_THE_REAL_DEVELOPED_SHIFT_AND_ITS_PHYSICAL_CURL_DETERMINE_ONE_GLOBAL_SIGNED_SPIN_AXIS_AND_ALL_ANGULAR_HEIGHTS_M33
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000

theorem kn_actual_the_one_flat_developed_physical_shift_selects_one_global_proper_polar_chart_and_its_signed_raw_angular_speed_without_an_angular_height_assumption
    (c:SpaceModel) (r₀:ℝ) (r0:0≤r₀) (q:SpaceModel) (hq:q∈actualRecoveryRadialExterior c r₀) (Z:SpaceModel→SpaceModel):
    let O:=actualRecoveryRadialExterior c r₀
    ContDiffOn ℝ 2 Z O → (∀y∈O,inner ℝ (y-c) (Z y)=0) →
    (∀y∈O,∀i j,actualRecoveryFlatKillingSlot Z y i j+actualRecoveryFlatKillingSlot Z y j i=0) →
    ∃(v:V3) (speed:ℝ) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel),0≤speed ∧ speed^2=sq3 v ∧
      (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=1 ∧
      (∀y∈O,(Z y).ofLp=cross3 v (y-c).ofLp) ∧
      ∀r θ φ:ℝ,r₀<r →
        let n:=R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))
        let a:=R (WithLp.toLp 2 ((-speed) • actualRoundAngularPhi θ φ))
        Z (c+r • n)=r • a:=by
  intro O smooth tangent kill
  have op:IsOpen O:=actual_recovery_radial_exterior_open c r₀
  let _ : PreconnectedSpace O:=actual_recovery_radial_exterior_preconnected c r₀ r0
  have connected:IsPreconnected O:=isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨A,t,_,skew,aff⟩:=actual_recovery_flat_Killing_is_same_affine Z O op connected q hq smooth kill
  let v:=actualRecoverySkewAxis A
  obtain ⟨_,shift⟩:=actual_recovery_centered_flat_Killing_has_no_translation Z A t c O op q hq aff skew
    (fun x hx=>by rw [←kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot];exact tangent x hx)
  obtain ⟨speed,R,sg,sq,det,rot⟩:=kn_actual_the_same_proper_counterrotated_frame_realizes_the_original_signed_axis_height_and_true_azimuthal_field v
  refine ⟨v,speed,R,sg,sq,det,shift,?_⟩
  intro r θ φ hr n a
  have ns:‖n‖=1:=by
    change ‖R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))‖=1
    rw [LinearIsometryEquiv.norm_map]
    let w:SpaceModel:=WithLp.toLp 2 (actualRoundAngularPoint θ φ)
    have id:‖w‖^2=1:=by
      rw [←real_inner_self_eq_norm_sq,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
      exact (actual_round_angular_metric_all_slots θ φ).1
    exact (sq_eq_one_iff.mp id).resolve_right (fun h=>by have nn:=norm_nonneg w;linarith only [h,nn])
  have hit:c+r • n∈O:=by
    change r₀<dist (c+r • n) c
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (r0.trans hr.le),ns,mul_one]
    exact hr
  have read:=shift (c+r • n) hit
  rw [add_sub_cancel_left] at read
  have angle:cross3 v n.ofLp=a.ofLp:=(rot θ φ).1
  ext i
  have e:=congrFun read i
  change Z (c+r • n) i=r*a i
  rw [e,←show cross3 v n.ofLp i=a i from congrFun angle i]
  fin_cases i <;> simp [cross3] <;> ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_flat_developed_physical_shift_selects_one_global_proper_polar_chart_and_its_signed_raw_angular_speed_without_an_angular_height_assumption
