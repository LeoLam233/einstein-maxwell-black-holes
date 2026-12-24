import TOD2_FORWARD_KN_ACTUAL_ORBIT_METRIC_CANCELS_THE_ENTIRE_MASS_MONOPOLE_IN_EVERY_SPATIAL_SLOT_M18

/-! Nine actual optical coefficients and all their Cartesian derivatives:
no fixed sky direction or equatorial restriction enters the bound. -/
namespace EMClassification.KNConverse
open Set Filter Function Metric ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000

def knActualOrbitRestResidual (P:Parameters) (i j:Ix3) (x:SpaceModel):ℝ:=
  knActualCartesianOpticalOrbitMetric P x i j-(if i=j then 1 else 0)

theorem kn_actual_same_optical_orbit_metric_has_all_uniform_second_order_remainder_jets
    (P:Parameters) :
    ∃R≥1,∀n:ℕ,∀i j:Ix3,∃C>0,∀x:SpaceModel,R<‖x‖→
      ‖iteratedFDeriv ℝ n (knActualOrbitRestResidual P i j) x‖≤C/‖x‖^(n+2) := by
  obtain ⟨O,η,η₀,Room⟩:=kn_actual_same_BL_compact_profile_has_genuine_far_room P
  let R:=max (1:ℝ) (max η⁻¹ (outer P-P.M+1))
  have R₁ : 1≤R:=le_max_left _ _
  have Rη : η⁻¹≤R:=(le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R,R₁,fun n i j=>?_⟩
  let v:=knActualOrbitQuadraticResidualProfile P i j
  let f:=fun y:SpaceModel=>(‖y‖⁻¹)^2*v (originalActualRadiusDirection y)
  obtain ⟨C,C₀,B⟩:=original_actual_compact_profile_times_radius_power_all_jets R η R₁ η₀ Rη v
    (knActualFarProfileRoom P) O Room (kn_actual_real_optical_residual_profile_is_smooth_on_the_whole_sky P i j) 2 n
  refine ⟨C,C₀,fun x X=>?_⟩
  have maps (y:SpaceModel) (Y:R<‖y‖):originalActualRadiusDirection y∈knActualFarProfileRoom P:=by
    have r:0<‖y‖:=zero_lt_one.trans (R₁.trans_lt Y)
    have h : ‖y‖⁻¹≤η:=by
      rw [show η=(η⁻¹)⁻¹ from (inv_inv η).symm]
      exact (inv_le_inv₀ r (inv_pos.mpr η₀)).mpr (Rη.trans Y.le)
    apply Room
    refine ⟨⟨(inv_pos.mpr r).le,h⟩,?_⟩
    change dist (‖y‖⁻¹ • y) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r),inv_mul_cancel₀ r.ne']
  have K : knActualOrbitRestResidual P i j=ᶠ[𝓝 x] f:=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem X).mono
      (fun y Y=>kn_actual_nine_physical_optical_coefficients_cancel_first_reciprocal_radial_order P y (maps y Y) i j)
  have J : knActualOrbitRestResidual P i j=ᶠ[𝓝[(univ:Set SpaceModel)] x] f:=by
    simpa only [nhdsWithin_univ] using K
  have Eq : iteratedFDeriv ℝ n (knActualOrbitRestResidual P i j) x=
      iteratedFDeriv ℝ n f x:=by
    simpa only [iteratedFDerivWithin_univ] using J.iteratedFDerivWithin_eq (𝕜:=ℝ) K.eq_of_nhds n
  rw [Eq]
  exact B x X

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_optical_orbit_metric_has_all_uniform_second_order_remainder_jets
