import TOD6_HORIZON_ACTUAL_CORNER_UNIFORM_CONE_LABEL_OPENING
import TOD6_HORIZON_ACTUAL_CORNER_TRUE_TOP_DISK_APERTURE_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- At the true corner one single top height can be chosen before
the transverse point: the entire original narrow top disk lies in
the same signed positive-gap label. -/
theorem horizon_corner_original_common_top_disks_arbitrarily_small
    (d : SpaceModel → ℝ) (hD : Continuous d) (d₀ : d 0 = 0)
    (x : ℕ → SpaceModel) (hx : Tendsto x atTop (𝓝 0)) (hPos : ∀ j, 0 < d (x j))
    (P : SpaceModel →L[ℝ] ℝ)
    (hP : Tendsto (fun j => fderiv ℝ d (x j)) atTop (𝓝 P))
    (axis : SpaceModel) (hn : ‖axis‖ = 1) (hAxis : 0 < P axis)
    (R C κ : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖))
    (hSigned : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      fderiv ℝ d y axis ≤ -κ ∨ κ ≤ fderiv ℝ d y axis) :
    ∃ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ a ∈ Ioo 0 ε, ∀ y : SpaceModel, ‖y‖ ≤ η*a →
      0 < d (a • axis+y) ∧ κ ≤ fderiv ℝ d (a • axis+y) axis := by
  obtain ⟨δ,hδ,hOpen⟩ := horizon_corner_uniform_cone_preserves_actual_axis_label d hD d₀ x hx hPos P hP
    axis hAxis (P axis/4) (by positivity) R C κ hR hC hκ hSmooth hH hSigned
  obtain ⟨η,hη,hDisk⟩ := horizon_corner_true_top_disk_in_fixed_dual_aperture P axis hn hAxis
  refine ⟨δ/2,half_pos hδ,η,hη,?_⟩
  intro a ha y hy
  let z := a • axis+y
  let r := ‖z‖
  let e := r⁻¹ • z
  obtain ⟨hr,hr₂,hnE,hE,hZ⟩ := hDisk a ha.1 y hy
  have hrδ : r < δ := hr₂.trans_lt (by linarith only [ha.2])
  have hA := hOpen e hnE hE r ⟨hr,hrδ⟩
  rwa [hZ] at hA

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_common_top_disks_arbitrarily_small

