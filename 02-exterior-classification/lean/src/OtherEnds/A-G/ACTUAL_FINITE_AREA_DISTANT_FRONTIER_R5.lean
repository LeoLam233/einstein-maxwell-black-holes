import TOD6_OTHER_END_ACTUAL_MISSING_REMOTE_FRONTIER_FORCES_TAIL_FILL_R2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TOD6_OTHER_END_FIXED_DISK_CENTERS_BOUNDED_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- A fixed actual Cartesian projection of finite plane measure forces
boundary labels arbitrarily far out, once the open component itself
has a point arbitrarily far out. The whole-tail case is ruled out by
the actual same linear projection, including any shift along its kernel. -/
theorem other_end_actual_finite_area_has_arbitrarily_distant_frontier
    (Ω : Set SpaceModel) (P : SpaceModel →L[ℝ] LabelPlane)
    (hSur : Surjective P) (e : SpaceModel) (he : e ≠ 0) (hKe : P e = 0)
    (hArea : volume (P '' Ω) < (⊤ : ENNReal))
    (hTail : ∀ r : ℝ, IsPreconnected {x : SpaceModel | r < ‖x‖})
    (hFar : ∀ r : ℝ, ∃ x ∈ Ω, r < ‖x‖) :
    ∀ r : ℝ, ∃ x ∈ frontier Ω, r < ‖x‖ := by
  intro r
  by_contra! h
  let E : Set SpaceModel := {x | r < ‖x‖}
  obtain ⟨u,hu,hR⟩ := hFar r
  have hDis : Disjoint E (frontier Ω) :=
    Set.disjoint_left.mpr fun x hx hf => (not_lt.mpr (h x hf)) hx
  have hFill : E ⊆ Ω :=
    other_end_actual_no_frontier_in_connected_tail_forces_tail_filling E Ω
      (hTail r) ⟨u,hR,hu⟩ hDis
  have hUniv : P '' E = Set.univ :=
    other_end_actual_projection_of_remote_full_tail_is_univ P hSur e he hKe r
  have hFull : (Set.univ : Set LabelPlane) ⊆ P '' Ω := hUniv ▸ image_mono hFill
  have hPos : volume (ball (0:LabelPlane) 1) ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have hBall : ∀ y : LabelPlane, volume (ball (0:LabelPlane) 1) ≤ volume (ball y 1) := by
    intro y
    rw [EuclideanSpace.volume_ball_fin_two,EuclideanSpace.volume_ball_fin_two]
  obtain ⟨C,hC⟩ := other_end_fixed_positive_projected_disks_bounded_centers
    volume (P '' Ω) 1 zero_lt_one _ hPos hBall hArea
  obtain ⟨y,hy⟩ := NormedSpace.exists_lt_norm ℝ LabelPlane C
  exact (not_lt_of_ge (hC y ((subset_univ _).trans hFull))) hy

end
end EMClassification
#print axioms EMClassification.other_end_actual_finite_area_has_arbitrarily_distant_frontier




