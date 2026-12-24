import TOD6_OTHER_END_ACTUAL_PLANE_MARGIN_TENDSTO_R4
open Set Filter Function
open scoped Topology
namespace EMClassification

theorem other_end_actual_uniform_radial_price_to_tendsto
    {F : Type*} [NormedAddCommGroup F] (f : SpaceModel → F) (z : F)
    (α C R : ℝ) (hα : 0 < α)
    (h : ∀ x : SpaceModel, R < ‖x‖ → ‖f x-z‖ ≤ C*‖x‖^(-α)) :
    Tendsto f (comap (fun x : SpaceModel => ‖x‖) atTop) (𝓝 z) := by
  let l := comap (fun x : SpaceModel => ‖x‖) atTop
  have hNorm : Tendsto (fun x : SpaceModel => ‖x‖) l atTop := tendsto_comap
  have hW : Tendsto (fun x : SpaceModel => C*‖x‖^(-α)) l (𝓝 0) := by
    have h' : Tendsto (fun r : ℝ => C*r^(-α)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop hα).const_mul C
    exact h'.comp hNorm
  have hSub : Tendsto (fun x : SpaceModel => f x-z) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((hNorm.eventually (eventually_gt_atTop R)).mono h) hW
  simpa only [sub_add_cancel,zero_add] using hSub.add (tendsto_const_nhds (x:=z))

end EMClassification
#print axioms EMClassification.other_end_actual_uniform_radial_price_to_tendsto
