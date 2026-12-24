import TOD2_WEDGE_INNER_BALL_R3
import TOD2_WEDGE_UNIFORM_ANGLE_R3
import INPUT_FOUNDATION

open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- C30R's lower angle for the actual gap follows from the true
Taylor price along positive short rays, without an assumed
lower bound on gap gradient or a noncoalescence premise. -/
theorem horizon_actual_corner_gap_common_gradient_angle
    (d : SpaceModel → ℝ) (P : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (o : SpaceModel) (R C l : ℝ)
    (hR : 0 < R) (hd : Continuous d) (hd₀ : d o = 0)
    (hC : 0 ≤ C) (hl : 0 < l) (hShort : l ≤ 1/8) (hSmall : 16*C*l ≤ 1)
    (hTaylor : ∀ x ∈ ball o R, 0 < d x → ∀ w, ‖w‖ ≤ 2*l →
      ∀ t ∈ Icc (0:ℝ) 1, (∀ s ∈ Icc (0:ℝ) t, 0 < d (x+s • w)) →
        |d (x+t • w) - d x - t*P x w| ≤ C*(d x+‖P x‖)*‖w‖^2*t^2) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 o, 0 < d x → δ ≤ ‖P x‖ := by
  let W := {x ∈ ball o R | 0 < d x}
  let K := closedBall o (R+l)
  have hInner : ∀ x ∈ W, ∃ y ∈ K, ∀ z ∈ ball y (l/4),
      0 < d z ∧ d z ≤ 2*(d x+‖P x‖) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := original_wedge_true_early_interior_ball d P C l x hd hx.2
      hC hl hShort hSmall (hTaylor x hx.1 hx.2)
    refine ⟨x+l • u,?_,h⟩
    have hU : ‖l • u‖ ≤ l := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hl.le
    have hX : ‖x-o‖ < R := by rw [← dist_eq_norm]; exact mem_ball.mp hx.1
    rw [mem_closedBall,dist_eq_norm,show x+l • u-o = (x-o)+l • u by abel]
    exact (norm_add_le _ _).trans (add_le_add hX.le hU)
  obtain ⟨δ,hδ,h⟩ := original_wedge_gradient_has_common_angle K W (isCompact_closedBall _ _)
    d (fun x => ‖P x‖) (l/4) 2 (by positivity) (by norm_num) o hd₀ hd.continuousAt hInner
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,isOpen_ball.mem_nhds (mem_ball_self hR)] with x hX hB hp
  exact hX ⟨hB,hp⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_gap_common_gradient_angle
