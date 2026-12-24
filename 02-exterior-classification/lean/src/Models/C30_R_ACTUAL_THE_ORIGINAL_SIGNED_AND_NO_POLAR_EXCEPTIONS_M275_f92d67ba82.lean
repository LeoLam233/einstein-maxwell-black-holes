import TOD2_FORWARD_KN_ACTUAL_THE_ENTIRE_ORIGINAL_ROUND_EXTERIOR_READS_ITS_PHYSICAL_IMAGINARY_ERNST_HEIGHT_FROM_ONE_SOURCE_GAUSS_ROTATION_AND_THE_SAME_CARTESIAN_SHIFT_WITH_NO_SPHERICAL_AXIS_EXCEPTIONS_M85

/-! Genuine frame sign, not a silently oriented developing map. This formula applies even at the rotational zeroes and at the equator. -/
 namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry SpatialChartCovariance
open scoped Topology Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000

private theorem original_signed_flux_on_a_true_shell_rechart
    (h J:SpinRealMatrix) (e:Tangent) (hd:0<h.det) (jn:J.det≠0):
    let k:=J.transpose*h*J
    let d:=J.transpose *ᵥ e
    J.transpose*(Real.sqrt h.det • knActualPhysicalSpinFluxMatrix (h⁻¹ *ᵥ e))*J=
      (if 0<J.det then (1:ℝ) else -1) • (Real.sqrt k.det • knActualPhysicalSpinFluxMatrix (k⁻¹ *ᵥ d)):=by
  intro k d
  have kh:k.det=J.det^2*h.det:=by dsimp only [k];rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose];ring
  have ku:IsUnit k.det:=isUnit_iff_ne_zero.mpr (kh.trans_ne (mul_pos (sq_pos_of_ne_zero jn) hd).ne')
  have ju:IsUnit J.transpose.det:=by rw [Matrix.det_transpose];exact isUnit_iff_ne_zero.mpr jn
  have hu:IsUnit h.det:=isUnit_iff_ne_zero.mpr hd.ne'
  let w:=k⁻¹ *ᵥ d
  have kw:k *ᵥ w=d:=by change k *ᵥ (k⁻¹ *ᵥ d)=d;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ku,Matrix.one_mulVec]
  have jt:J.transpose *ᵥ (h *ᵥ (J *ᵥ w))=J.transpose *ᵥ e:=by
    change (J.transpose*h*J) *ᵥ w=J.transpose *ᵥ e at kw
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at kw
    exact kw
  have he:h *ᵥ (J *ᵥ w)=e:=by
    have cancel (u:Tangent):J.transpose⁻¹ *ᵥ (J.transpose *ᵥ u)=u:=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ju,Matrix.one_mulVec]
    exact ((cancel _).symm.trans (congrArg (fun v:Tangent=>J.transpose⁻¹ *ᵥ v) jt)).trans (cancel _)
  have v:J *ᵥ w=h⁻¹ *ᵥ e:=by
    conv_rhs=>rw [←he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  have sq:Real.sqrt k.det=Real.sqrt h.det*|J.det|:=by
    rw [kh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,mul_comm]
  have sign:(if 0<J.det then (1:ℝ) else -1)*|J.det|=J.det:=by
    split_ifs with pos
    · rw [abs_of_pos pos,one_mul]
    · rw [abs_of_nonpos (le_of_not_gt pos),neg_one_mul,neg_neg]
  rw [Matrix.mul_smul,Matrix.smul_mul,←v,kn_actual_any_three_dimensional_jacobian_pulls_back_the_area_matrix_of_its_image_vector_with_its_signed_determinant,smul_smul,sq,smul_smul]
  congr 1
  calc
    Real.sqrt h.det*J.det=Real.sqrt h.det*((if 0<J.det then (1:ℝ) else -1)*|J.det|):=by rw [sign]
    _=_:=by ring


theorem kn_actual_the_real_native_angular_Ernst_height_is_the_height_along_the_same_physical_rotation_with_its_actual_source_chart_handedness_on_the_entire_raw_shell
    (f:SpaceModel→SpaceModel) (ξ:SpaceModel→Tangent) (c y:SpaceModel) (v e:Tangent) (h:SpinRealMatrix)
    (μ b:ℝ) (mp:0<μ) (far:0<dist y c) (fs:ContDiffAt ℝ 2 f y)
    (xs:∀i,DifferentiableAt ℝ (fun z=>ξ z i) (f y))
    (hs:∀i j,h i j=h j i) (hp:∀w:Tangent,w≠0→0<spinPhysicalQuadratic h w) (hd:0<h.det):
    let ρ:=dist y c
    let r:=(y-c).ofLp
    let J:=actualChartJacobian f y
    let A:=actualSpinFrame h
    A.transpose*actualRecoveryRotationHalfExterior ξ (f y)*A=b • knActualPhysicalSpinFluxMatrix (A.transpose *ᵥ e) →
    J.transpose*h*J=(μ^2/ρ^2) • (1:SpinRealMatrix) → J.transpose *ᵥ e=(ρ^2)⁻¹ • r →
    actualRecoveryCovectorPull f ξ=ᶠ[𝓝 y]knActualOriginalCartesianRotationLowered μ c v →
    (if 0<J.det then (1:ℝ) else -1)*b=μ*dot3 v (ρ⁻¹ • r) ∧ b^2=(μ*dot3 v (ρ⁻¹ • r))^2:=by
  intro ρ r J A source gram elec mix
  have q:knActualOriginalUnscaledRadiusSquared c y=ρ^2:=kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center c y
  have qr:sq3 r=ρ^2:=by
    change sq3 (y-c).ofLp=dist y c^2
    rw [dist_eq_norm,←real_inner_self_eq_norm_sq,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
    rfl
  have jp:J.det≠0:=by
    intro bad
    have hh:=congrArg Matrix.det gram
    change (J.transpose*h*J).det=((μ^2/ρ^2) • (1:SpinRealMatrix)).det at hh
    rw [Matrix.det_mul,bad,mul_zero,Matrix.det_smul,Matrix.det_one,mul_one] at hh
    exact (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ mp.ne') (pow_ne_zero _ far.ne'))) hh.symm
  let R:=actualRecoveryRotationHalfExterior ξ (f y)
  let s:ℝ:=if 0<J.det then 1 else -1
  have old:=kn_actual_the_measured_spatial_half_exterior_equality_in_one_positive_triad_gives_literal_flux_on_every_original_coordinate_pair R h e b hs hp source
  have p:=actual_recovery_rotation_half_exterior_pulls_through_true_chart (fun _=>(1:SpinRealMatrix)) f ξ y fs (isUnit_iff_ne_zero.mpr jp)
    (Filter.Eventually.of_forall (fun _=>Matrix.transpose_one)) (by simp) (fun _ _=>differentiableAt_const _) xs
  have tr:actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) y=
      (s*b) • (Real.sqrt (J.transpose*h*J).det • knActualPhysicalSpinFluxMatrix ((J.transpose*h*J)⁻¹ *ᵥ (J.transpose *ᵥ e))):=by
    change actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) y=J.transpose*R*J at p
    rw [p,old,Matrix.mul_smul,Matrix.smul_mul,original_signed_flux_on_a_true_shell_rechart h J e hd jp]
    change b • (s • _)=(s*b) • _
    rw [smul_smul,mul_comm b s]
  have slot(i:Ix3):(fun z=>(actualRecoveryCovectorPull f ξ z) i)=ᶠ[𝓝 y](fun z=>knActualOriginalCartesianRotationLowered μ c v z i):=mix.mono (fun _ hz=>congrFun hz i)
  have same:actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) y=actualRecoveryRotationHalfExterior (knActualOriginalCartesianRotationLowered μ c v) y:=by
    ext i j
    change (1/2:ℝ)*(fderiv ℝ (fun z=>(actualRecoveryCovectorPull f ξ z) j) y (endUnitAxis i)-fderiv ℝ (fun z=>(actualRecoveryCovectorPull f ξ z) i) y (endUnitAxis j))=_
    rw [(slot j).fderiv_eq,(slot i).fderiv_eq]; rfl
  have cart:=kn_actual_a_literal_cartesian_original_rotation_in_the_conformal_metric_has_the_same_complete_radial_rotation_two_form_even_on_its_rotational_axis μ c y v (q.trans_ne (pow_ne_zero 2 far.ne'))
  change actualRecoveryRotationHalfExterior (knActualOriginalCartesianRotationLowered μ c v) y=knActualPhysicalSpinFluxMatrix ((μ^2/(knActualOriginalUnscaledRadiusSquared c y)^2*dot3 v r) • r) at cart
  rw [q] at cart
  rw [same,cart,gram,elec] at tr
  have answer:=kn_actual_the_true_radial_Gauss_Hodge_density_and_the_same_raw_rotation_on_the_unscaled_developed_metric_fix_the_signed_height_on_every_level_without_an_azimuthal_chart r v μ ρ (s*b) mp far qr tr
  refine ⟨answer,?_⟩
  rw [←answer,mul_pow]
  have ss:s^2=1:=by dsimp only [s];split_ifs <;> norm_num
  rw [ss,one_mul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_native_angular_Ernst_height_is_the_height_along_the_same_physical_rotation_with_its_actual_source_chart_handedness_on_the_entire_raw_shell
