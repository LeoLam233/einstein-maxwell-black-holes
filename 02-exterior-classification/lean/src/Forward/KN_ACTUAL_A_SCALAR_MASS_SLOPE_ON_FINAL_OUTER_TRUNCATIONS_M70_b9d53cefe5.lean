import TOD2_FORWARD_KN_ACTUAL_AN_ADVERSARIALLY_MOVING_CARTESIAN_ANGULAR_READ_CONVERTS_RAYWISE_INVERSE_MASS_LIMITS_TO_A_UNIFORM_ESTIMATE_WITHOUT_SPHERE_DERIVATIVES_M69
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem kn_actual_a_genuine_radial_slope_for_the_same_physical_scalar_gives_uniform_all_angle_cartesian_control_without_rewriting_any_metric_or_Ernst_charts
    (p:SpaceModel→ℝ) (m:ℝ)
    (ray:∀x:ℝ→SpaceModel,(∀ᶠ r:ℝ in atTop,‖x r‖=r)→Tendsto (fun r=>p (x r)/r) atTop (𝓝 m)):
    ∀ε:ℝ,0<ε→∃R:ℝ,∀y:SpaceModel,R<‖y‖→|p y/‖y‖-m|<ε:=by
  let g:=fun y:SpaceModel=>p y/‖y‖
  have actual (x:ℝ→SpaceModel) (rad:∀ᶠ r:ℝ in atTop,‖x r‖=r):Tendsto (g∘x) atTop (𝓝 m):=by
    apply (ray x rad).congr'
    filter_upwards [rad] with r h
    change p (x r)/r=p (x r)/‖x r‖
    rw [h]
  exact kn_actual_convergence_on_every_genuine_moving_angular_ray_of_the_original_cartesian_end_has_one_uniform_far_radius_for_all_directions g m actual

theorem kn_actual_a_positive_uniform_cartesian_radial_slope_makes_the_measured_physical_scalar_diverge_on_every_entire_truncated_tail
    (p:SpaceModel→ℝ) (m R:ℝ) (mp:0<m)
    (tail:∀ε:ℝ,0<ε→∃K:ℝ,∀y:SpaceModel,K<‖y‖→|p y/‖y‖-m|<ε):
    ∀b:ℝ,∃n:ℕ,∀y:SpaceModel,R+n<‖y‖→b<p y:=by
  obtain ⟨K,small⟩:=tail (m/2) (half_pos mp)
  intro b
  obtain ⟨n,big⟩:=exists_nat_gt (max K (max 0 (b/(m/2)))-R)
  refine ⟨n,?_⟩
  intro y hy
  have h:max K (max 0 (b/(m/2)))<‖y‖:=by linarith only [hy,big]
  have yr:0<‖y‖:=((le_max_left ..).trans (le_max_right K _)).trans_lt h
  have yh:b/(m/2)<‖y‖:=((le_max_right ..).trans (le_max_right K _)).trans_lt h
  have low:-(m/2)<p y/‖y‖-m:=(abs_lt.mp (small y ((le_max_left ..).trans_lt h))).1
  have lb:m/2<p y/‖y‖:=by linarith only [low]
  have prec:= (lt_div_iff₀ yr).mp lb
  have paid:= (div_lt_iff₀ (half_pos mp)).mp yh
  linarith only [prec,paid]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_radial_slope_for_the_same_physical_scalar_gives_uniform_all_angle_cartesian_control_without_rewriting_any_metric_or_Ernst_charts
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_positive_uniform_cartesian_radial_slope_makes_the_measured_physical_scalar_diverge_on_every_entire_truncated_tail
