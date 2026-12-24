import TOD2_FORWARD_KN_ACTUAL_THE_HALF_EXTERIOR_OF_THE_ORIGINAL_SHIFT_IS_THE_ROTATION_OF_ITS_OWN_TRUE_SECOND_FIELD_IN_THE_ACTUAL_ORIENTED_SPATIAL_SPIN_FRAME_M52
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_CYLINDER_RADIUS_AND_LOG_POTENTIAL_YIELD_THE_THREE_NORMAL_ELECTRIC_READINGS_IN_ITS_TRUE_POLAR_COORDINATES_M36

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic PairedGeometry SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6700000

theorem kn_actual_the_measured_spatial_half_exterior_equality_in_one_positive_triad_gives_literal_flux_on_every_original_coordinate_pair
    (R h:SpinRealMatrix) (e:Tangent) (b:ℝ) (hs:∀i j,h i j=h j i)
    (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v):
    let J:=actualSpinFrame h
    J.transpose*R*J=b • knActualPhysicalSpinFluxMatrix (J.transpose *ᵥ e) →
      R=b • (Real.sqrt h.det • knActualPhysicalSpinFluxMatrix (h⁻¹ *ᵥ e)):=by
  intro J measured
  let C:=actualSpinCoframe h
  let B:=b • (Real.sqrt h.det • knActualPhysicalSpinFluxMatrix (h⁻¹ *ᵥ e))
  have jc:J*C=1:=(actual_spin_coframe_dual_exact h hs hp).2
  have tr:C.transpose*J.transpose=1:=by rw [←Matrix.transpose_mul,jc,Matrix.transpose_one]
  have same:J.transpose*R*J=J.transpose*B*J:=by
    dsimp only [B]
    rw [Matrix.mul_smul,Matrix.smul_mul,(kn_actual_the_positive_true_spatial_spin_frame_declares_the_source_Hodge_flux_in_its_own_oriented_electric_components h e hs hp).2]
    exact measured
  have cancel (A:SpinRealMatrix):C.transpose*(J.transpose*A*J)*C=A:=by
    calc
      _=(C.transpose*J.transpose)*A*(J*C):=by noncomm_ring
      _=A:=by rw [jc,tr,one_mul,mul_one]
  exact (cancel R).symm.trans ((congrArg (fun m:SpinRealMatrix=>C.transpose*m*C) same).trans (cancel B))

def knActualRawRoundSpatialMetric (μ N θ:ℝ):SpinRealMatrix:=
  Matrix.diagonal (![μ^2/N^2,μ^2,μ^2*(Real.sin θ)^2]:Tangent)

theorem kn_actual_the_raw_round_metric_volume_times_its_raised_radial_electric_read_is_mass_times_the_true_spherical_density
    (μ N θ:ℝ) (mp:0<μ) (np:0<N) (ang:0<Real.sin θ):
    let h:=knActualRawRoundSpatialMetric μ N θ
    let e:Tangent:=![N⁻¹,0,0]
    Real.sqrt h.det*(h⁻¹ *ᵥ e) 0=μ*Real.sin θ:=by
  intro h e
  have hd:h.det=(μ^3*Real.sin θ/N)^2:=by
    rw [show h.det=∏i:Ix3,(![μ^2/N^2,μ^2,μ^2*(Real.sin θ)^2]:Tangent) i from Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
    ring
  have hp:0<μ^3*Real.sin θ/N:=div_pos (mul_pos (pow_pos mp _) ang) np
  have hu:IsUnit h.det:=isUnit_iff_ne_zero.mpr (hd.trans_ne (pow_ne_zero _ hp.ne'))
  let y:Tangent:=![N/μ^2,0,0]
  have r:h *ᵥ y=e:=by
    funext i
    fin_cases i <;> simp [h,knActualRawRoundSpatialMetric,Matrix.mulVec,dotProduct,e,y,Matrix.diagonal_apply]
    field_simp [mp.ne',np.ne']
  have up:h⁻¹ *ᵥ e=y:=by rw [←r,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  rw [hd,Real.sqrt_sq hp.le,up]
  change μ^3*Real.sin θ/N*(N/μ^2)=μ*Real.sin θ
  field_simp [mp.ne',np.ne']

theorem kn_actual_the_original_half_exterior_on_one_unscaled_spherical_latitude_fixes_its_physical_angular_height_with_the_true_ADM_mass
    (x:SpaceModel) (μ N om b:ℝ) (mp:0<μ) (np:0<N) (ang:0<Real.sin (x 1))
    (ξ:SpaceModel→Tangent)
    (clock:(fun z=>ξ z 1)=ᶠ[𝓝 x](fun _=>0))
    (turn:(fun z=>ξ z 2)=ᶠ[𝓝 x](fun z=>μ^2*om*Real.sin (z 1)^2)):
    let h:=knActualRawRoundSpatialMetric μ N (x 1)
    let e:Tangent:=![N⁻¹,0,0]
    let R:=actualRecoveryRotationHalfExterior ξ x
    let J:=actualSpinFrame h
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    J.transpose*R*J=b • knActualPhysicalSpinFluxMatrix (J.transpose *ᵥ e) →
    b=μ*om*Real.cos (x 1):=by
  intro h e R J pos eq
  have sy:∀i j,h i j=h j i:=fun i j=>by
    by_cases v:i=j
    · subst j; rfl
    · simp [h,knActualRawRoundSpatialMetric,v,Ne.symm v]
  have U:=kn_actual_the_measured_spatial_half_exterior_equality_in_one_positive_triad_gives_literal_flux_on_every_original_coordinate_pair R h e b sy pos eq
  have c:=congrArg (fun A:SpinRealMatrix=>A 1 2) U
  change (1/2:ℝ)*(normCutSpatialPartial (fun z=>ξ z 2) x 1-normCutSpatialPartial (fun z=>ξ z 1) x 2)=b*(Real.sqrt h.det*(h⁻¹ *ᵥ e) 0) at c
  have norm:=kn_actual_the_raw_round_metric_volume_times_its_raised_radial_electric_read_is_mass_times_the_true_spherical_density μ N (x 1) mp np ang
  change Real.sqrt h.det*(h⁻¹ *ᵥ e) 0=μ*Real.sin (x 1) at norm
  rw [norm] at c
  let θ:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) (1:Ix3)
  have st:=(((θ.hasFDerivAt (x:=x)).sin.pow 2).const_mul (μ^2*om))
  have del:normCutSpatialPartial (fun z=>ξ z 2) x 1=μ^2*om*(2*Real.sin (x 1)*Real.cos (x 1)):=by
    unfold normCutSpatialPartial
    rw [turn.fderiv_eq]
    change fderiv ℝ (fun z:SpaceModel=>μ^2*om*Real.sin (θ z)^2) x (endUnitAxis 1)=_
    rw [st.fderiv]
    simp [θ,endUnitAxis,smul_eq_mul]
  have dz:normCutSpatialPartial (fun z=>ξ z 1) x 2=0:=by
    unfold normCutSpatialPartial
    rw [clock.fderiv_eq]
    simp
  rw [del,dz,sub_zero] at c
  have pos':0<μ*Real.sin (x 1):=mul_pos mp ang
  apply (mul_right_cancel₀ pos'.ne')
  linarith only [c]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_half_exterior_on_one_unscaled_spherical_latitude_fixes_its_physical_angular_height_with_the_true_ADM_mass
