import TOD4_GRAPH_ACTUAL_OUTER_RAY_MOVED_KERNEL_FUBINI_R2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The same original Cartesian ball of radius 2R has diameter
price 4R. Dividing the true ray kernel by the ball's Haar volume
removes every R from the height constant. -/
namespace EMClassification.Tod4
open Set MeasureTheory Metric
noncomputable section

theorem actualOuterHeight_true_ball_two_rays_have_diameter_four_R
    (R : ℝ) (x y : SpaceModel) (X : x∈ball (0:SpaceModel) (2*R))
    (Y : y∈ball (0:SpaceModel) (2*R)) : ‖y-x‖≤4*R := by
  have A : ‖x‖<2*R := by simpa only [mem_ball,dist_eq_norm,sub_zero] using X
  have B : ‖y‖<2*R := by simpa only [mem_ball,dist_eq_norm,sub_zero] using Y
  exact (norm_sub_le _ _).trans (by linarith only [A,B])

theorem actualOuterHeight_native_ball_volume_ratio_is_radius_independent
    (R : ℝ) (R0 : 0<R)
    (V0 : 0<(volume : Measure SpaceModel).real (ball (0:SpaceModel) 1)) :
    ((4*R)^3/3)/((volume : Measure SpaceModel).real (ball (0:SpaceModel) (2*R))) =
      8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))) := by
  let V := (volume : Measure SpaceModel).real (ball (0:SpaceModel) 1)
  have H : (volume : Measure SpaceModel).real (ball (0:SpaceModel) (2*R))=(2*R)^3*V := by
    unfold V Measure.real
    rw [Measure.addHaar_ball_of_pos volume (0:SpaceModel) (by positivity : 0<2*R),
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤(2*R)^3)]
  have Z : V≠0 := V0.ne'
  change ((4*R)^3/3)/((volume : Measure SpaceModel).real (ball (0:SpaceModel) (2*R)))=8/(3*V)
  rw [H]
  field_simp [R0.ne',Z]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_true_ball_two_rays_have_diameter_four_R
#print axioms EMClassification.Tod4.actualOuterHeight_native_ball_volume_ratio_is_radius_independent
