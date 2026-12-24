import TOD2_FORWARD_KN_ACTUAL_A_SCALAR_MASS_SLOPE_ON_EVERY_MOVING_RAY_YIELDS_ONE_UNIFORM_WHOLE_TAIL_BOUND_AND_ALL_CO_FINAL_OUTER_TRUNCATIONS_M70
import TOD2_FORWARD_KN_ACTUAL_EVERY_UNSCALED_ORIGINAL_PHYSICAL_ADM_ERNST_CHART_PAYS_THE_TRUE_RADIAL_SCALAR_SLOPE_ONE_OVER_MASS_AND_RETURNS_THE_PHYSICAL_FAR_POSITIVE_BRANCH_M55
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem kn_actual_the_entire_same_reduced_complex_potential_ray_receipt_implies_a_uniform_all_angle_bound_on_its_true_real_scalar
    (Er:SpaceTimeModel→ℂ) (τ μ:ℝ)
    (ray:∀x:ℝ→SpaceModel,(∀ᶠ r:ℝ in atTop,‖x r‖=r)→
      let V:=fun r:ℝ=>knActualOriginalReducedSecondPotential Er (restTimeWrittenSlice τ (x r))
      Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 μ⁻¹) ∧
      Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0) ∧ Tendsto (fun r:ℝ=> -(V r).re) atTop atTop):
    let p:=fun y:SpaceModel=> -(knActualOriginalReducedSecondPotential Er (restTimeWrittenSlice τ y)).re
    ∀ε:ℝ,0<ε→∃R:ℝ,∀y:SpaceModel,R<‖y‖→|p y/‖y‖-μ⁻¹|<ε:=by
  intro p
  apply kn_actual_a_genuine_radial_slope_for_the_same_physical_scalar_gives_uniform_all_angle_cartesian_control_without_rewriting_any_metric_or_Ernst_charts p μ⁻¹
  exact fun x h=>(ray x h).1

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_entire_same_reduced_complex_potential_ray_receipt_implies_a_uniform_all_angle_bound_on_its_true_real_scalar
