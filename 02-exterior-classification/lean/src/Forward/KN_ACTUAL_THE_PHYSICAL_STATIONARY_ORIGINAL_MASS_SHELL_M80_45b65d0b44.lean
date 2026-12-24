import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_TRUE_SHELL_CHART_AND_ANY_PHYSICAL_SECTION_CHART_AUTOMATICALLY_REGISTER_THE_SAME_OLD_METRIC_SHIFT_AND_INVERSE_EUCLIDEAN_GRAM_M77
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_DEVELOPED_ORIGINAL_SHIFT_SELECTS_A_SINGLE_PROPER_POLAR_FRAME_AND_CONSTANT_PHYSICAL_ANGULAR_SPEED_BEFORE_READING_ANY_MAGNETIC_HEIGHT_M62
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry
open scoped Topology Matrix BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

def knActualOriginalUnscaledRadiusSquared (c x:SpaceModel):ℝ:=
  (x 0-c 0)^2+(x 1-c 1)^2+(x 2-c 2)^2

def knActualOriginalCartesianRotationLowered (μ:ℝ) (c:SpaceModel) (a:Tangent) (x:SpaceModel):Tangent:=
  (μ^2/knActualOriginalUnscaledRadiusSquared c x) • cross3 a (x-c).ofLp

theorem kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center
    (c z:SpaceModel):knActualOriginalUnscaledRadiusSquared c z=dist z c^2:=by
  rw [dist_eq_norm,←real_inner_self_eq_norm_sq,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
  change (z 0-c 0)^2+(z 1-c 1)^2+(z 2-c 2)^2=(z 0-c 0)*(z 0-c 0)+(z 1-c 1)*(z 1-c 1)+(z 2-c 2)*(z 2-c 2)
  ring

theorem kn_actual_the_same_developed_stationary_metric_covector_on_the_real_section_is_the_mass_normalized_rotation_form_in_every_cartesian_direction
    {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] (Q:SpaceModel→M) (g:MetricField M)
    (T:(z:M)→TVec z) (u:SpaceModel→ℝ) (c x:SpaceModel) (a:Tangent) (μ:ℝ) (mp:0<μ)
    (radius:dist x c=μ*Real.exp (u x))
    (rot:(knActualDevelopedOriginalSpatialShift Q g T u x).ofLp=cross3 a (x-c).ofLp):
    knActualNativeMapOneform Q (fun p=>g p (T p)) x=knActualOriginalCartesianRotationLowered μ c a x:=by
  have rad:knActualOriginalUnscaledRadiusSquared c x=μ^2*Real.exp (u x)^2:=by
    rw [kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center,radius,mul_pow]
  funext i
  let v:=knActualNativeMapOneform Q (fun p=>g p (T p)) x i
  have r:Real.exp (2*u x)*v=cross3 a (x-c).ofLp i:=congrFun rot i
  rw [show (2:ℝ)*u x=u x+u x by ring,Real.exp_add] at r
  change v=μ^2/knActualOriginalUnscaledRadiusSquared c x*cross3 a (x-c).ofLp i
  rw [rad,←r]
  field_simp [mp.ne',Real.exp_ne_zero (u x)]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_developed_stationary_metric_covector_on_the_real_section_is_the_mass_normalized_rotation_form_in_every_cartesian_direction
