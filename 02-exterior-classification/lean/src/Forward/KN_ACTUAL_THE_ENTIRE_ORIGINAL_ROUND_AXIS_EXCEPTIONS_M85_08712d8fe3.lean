import TOD2_FORWARD_KN_ACTUAL_THE_LITERAL_ROTATION_OF_THE_METRICALLY_LOWERED_ORIGINAL_SHIFT_ON_THE_ENTIRE_RAW_CARTESIAN_SHELL_YIELDS_ITS_SMOOTH_RADIAL_AXIS_HEIGHT_WITHOUT_POLAR_SINGULARITIES_M83
import TOD2_FORWARD_KN_ACTUAL_THE_UNSCALED_CARTESIAN_GAUSS_HODGE_DENSITY_IDENTIFIES_THE_GENUINE_SIGNED_MAGNETIC_HEIGHT_OF_A_SINGLE_DEVELOPED_ROTATION_AT_EVERY_AXIS_AND_ORDINARY_POINT_M80
import TOD2_FORWARD_KN_ACTUAL_THE_HODGE_ROTATION_TWOFORM_OF_THE_TRUE_ELECTRIC_COVECTOR_TRANSPORTS_THROUGH_ANY_POSITIVE_SPATIAL_JACOBIAN_WITHOUT_MAKING_BOTH_PHYSICAL_TRIADS_AGREE_M72
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry SpatialChartCovariance
open scoped Topology Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem kn_actual_a_single_true_native_Gauss_measurement_in_any_genuinely_oriented_source_chart_fixes_the_original_angular_Ernst_height_at_every_point_of_the_developed_mass_shell_even_on_the_axis
    (f:SpaceModel→SpaceModel) (ξ:SpaceModel→Tangent) (c y:SpaceModel) (v e:Tangent) (h:SpinRealMatrix)
    (μ b:ℝ) (mp:0<μ) (far:0<dist y c) (fs:ContDiffAt ℝ 2 f y)
    (jp:0<(actualChartJacobian f y).det) (xs:∀i,DifferentiableAt ℝ (fun z=>ξ z i) (f y))
    (hs:∀i j,h i j=h j i) (hp:∀w:Tangent,w≠0→0<spinPhysicalQuadratic h w) (hd:0<h.det):
    let ρ:=dist y c
    let r:=(y-c).ofLp
    let J:=actualChartJacobian f y
    let A:=actualSpinFrame h
    A.transpose*actualRecoveryRotationHalfExterior ξ (f y)*A=b • knActualPhysicalSpinFluxMatrix (A.transpose *ᵥ e) →
    J.transpose*h*J=(μ^2/ρ^2) • (1:SpinRealMatrix) → J.transpose *ᵥ e=(ρ^2)⁻¹ • r →
    actualRecoveryCovectorPull f ξ=ᶠ[𝓝 y]knActualOriginalCartesianRotationLowered μ c v →
    b=μ*dot3 v (ρ⁻¹ • r):=by
  intro ρ r J A source gram elec mix
  have q:knActualOriginalUnscaledRadiusSquared c y=ρ^2:=kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center c y
  have qr:sq3 r=ρ^2:=by
    change sq3 (y-c).ofLp=dist y c^2
    rw [dist_eq_norm,←real_inner_self_eq_norm_sq,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
    rfl
  have tr:=kn_actual_a_measured_half_exterior_on_the_old_original_room_is_the_true_half_exterior_in_any_positive_round_latitude_relabeling_without_a_new_Killing_or_Hodge_equation f ξ y h e b fs jp xs hs hp hd source
  change actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) y=b • (Real.sqrt (J.transpose*h*J).det • knActualPhysicalSpinFluxMatrix ((J.transpose*h*J)⁻¹ *ᵥ (J.transpose *ᵥ e))) at tr
  have slot(i:Ix3):(fun z=>(actualRecoveryCovectorPull f ξ z) i)=ᶠ[𝓝 y](fun z=>knActualOriginalCartesianRotationLowered μ c v z i):=mix.mono (fun _ hz=>congrFun hz i)
  have same:actualRecoveryRotationHalfExterior (actualRecoveryCovectorPull f ξ) y=actualRecoveryRotationHalfExterior (knActualOriginalCartesianRotationLowered μ c v) y:=by
    ext i j
    change (1/2:ℝ)*(fderiv ℝ (fun z=>(actualRecoveryCovectorPull f ξ z) j) y (endUnitAxis i)-fderiv ℝ (fun z=>(actualRecoveryCovectorPull f ξ z) i) y (endUnitAxis j))=_
    rw [(slot j).fderiv_eq,(slot i).fderiv_eq];rfl
  have cart:=kn_actual_a_literal_cartesian_original_rotation_in_the_conformal_metric_has_the_same_complete_radial_rotation_two_form_even_on_its_rotational_axis μ c y v (q.trans_ne (pow_ne_zero 2 far.ne'))
  change actualRecoveryRotationHalfExterior (knActualOriginalCartesianRotationLowered μ c v) y=knActualPhysicalSpinFluxMatrix ((μ^2/(knActualOriginalUnscaledRadiusSquared c y)^2*dot3 v r) • r) at cart
  rw [q] at cart
  rw [same,cart,gram,elec] at tr
  exact kn_actual_the_true_radial_Gauss_Hodge_density_and_the_same_raw_rotation_on_the_unscaled_developed_metric_fix_the_signed_height_on_every_level_without_an_azimuthal_chart r v μ ρ b mp far qr tr

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_true_native_Gauss_measurement_in_any_genuinely_oriented_source_chart_fixes_the_original_angular_Ernst_height_at_every_point_of_the_developed_mass_shell_even_on_the_axis
