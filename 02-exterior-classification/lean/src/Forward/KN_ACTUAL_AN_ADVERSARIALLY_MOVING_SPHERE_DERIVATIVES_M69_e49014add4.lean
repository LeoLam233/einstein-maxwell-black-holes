import integration_tod3.RecoveryActualOuterChordEstimate
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000

theorem kn_actual_convergence_on_every_genuine_moving_angular_ray_of_the_original_cartesian_end_has_one_uniform_far_radius_for_all_directions
    {E:Type*} [PseudoMetricSpace E] (F:SpaceModel→E) (b:E)
    (rays:∀x:ℝ→SpaceModel,(∀ᶠ r:ℝ in atTop,‖x r‖=r)→Tendsto (F∘x) atTop (𝓝 b)):
    ∀ε:ℝ,0<ε→∃R:ℝ,∀y:SpaceModel,R<‖y‖→dist (F y) b<ε:=by
  classical
  intro ε pos
  let bad:=fun r:ℝ=>∃y:SpaceModel,‖y‖=r ∧ ε≤dist (F y) b
  let x:=fun r:ℝ=>if h:bad r then Classical.choose h else r • endUnitAxis (0:Ix3)
  have rad:∀ᶠ r:ℝ in atTop,‖x r‖=r:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    by_cases u:bad r
    · simpa only [x,dite_eq_left u] using (Classical.choose_spec u).1
    · simp only [x,dite_eq_right u,norm_smul,Real.norm_of_nonneg rp,actual_recovery_end_axis_norm,mul_one]
  obtain ⟨R,s⟩:=eventually_atTop.mp ((rays x rad).eventually (ball_mem_nhds b pos))
  refine ⟨R,?_⟩
  intro y hy
  by_contra hn
  have h:bad ‖y‖:=⟨y,rfl,le_of_not_gt hn⟩
  have f:dist (F (x ‖y‖)) b<ε:=s _ hy.le
  exact ((show ε≤dist (F (x ‖y‖)) b by simpa only [x,dite_eq_left h] using (Classical.choose_spec h).2)).not_gt f

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_convergence_on_every_genuine_moving_angular_ray_of_the_original_cartesian_end_has_one_uniform_far_radius_for_all_directions
