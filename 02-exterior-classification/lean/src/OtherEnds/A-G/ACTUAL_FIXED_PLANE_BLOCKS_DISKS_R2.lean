import TOD6_OTHER_END_ACTUAL_ESCAPE_RADIAL_LIMIT_SUBSEQUENCE
import TOD6_OTHER_END_FIXED_DISK_CENTERS_BOUNDED_R2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- One fixed projection with nonzero limiting radial projection
cannot contain fixed disks at every escaping label. The bound is on
the projected region itself, not on a separately selected cover. -/
theorem other_end_actual_fixed_plane_finite_area_blocks_escaping_lifted_disks
    (A : Set LabelPlane) (hArea : volume A < (⊤ : ENNReal))
    (P : SpaceModel →L[ℝ] LabelPlane) (r : ℝ) (hr : 0 < r)
    (x : ℕ → SpaceModel) (d : SpaceModel) (hd : P d ≠ 0)
    (hEsc : Tendsto (fun n => ‖x n‖) atTop atTop)
    (hRad : Tendsto (fun n => ‖x n‖⁻¹ • x n) atTop (𝓝 d))
    (hDisk : ∀ᶠ n in atTop, ball (P (x n)) r ⊆ A) : False := by
  have hBall : ∀ y : LabelPlane, volume (ball (0:LabelPlane) r) ≤ volume (ball y r) := by
    intro y
    rw [EuclideanSpace.volume_ball_fin_two,EuclideanSpace.volume_ball_fin_two]
  have hPos : volume (ball (0:LabelPlane) r) ≠ 0 := (measure_ball_pos volume _ hr).ne'
  obtain ⟨C,hC⟩ := other_end_fixed_positive_projected_disks_bounded_centers
    volume A r hr (volume (ball (0:LabelPlane) r)) hPos hBall hArea
  have hPE := other_end_normalized_escape_projects_to_infinite_radius P x d hEsc hRad hd
  have hur : ∀ᶠ n : ℕ in atTop, C < ‖P (x n)‖ :=
    hPE.eventually (eventually_gt_atTop C)
  obtain ⟨n,hn⟩ := (hur.and hDisk).exists
  exact (not_lt_of_ge (hC (P (x n)) hn.2)) hn.1

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_plane_finite_area_blocks_escaping_lifted_disks


