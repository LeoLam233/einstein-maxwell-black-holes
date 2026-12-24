import TOD4_GRAPH_FACE_ACTUAL_ANGULAR_HOMOGENEITY_R4

/-! Both normal and tangential projections use the same
Euclidean normal plane. The compact buffer for the flatness
argument is an actual closed physical ball about its axis. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFaceNormalProjection_norm_le (x : SpaceTimeModel) :
    ‖actualFaceNormalProjection x‖≤‖x‖ := by
  have p : ‖actualFaceNormalProjection x‖^2≤‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Ix4=>ℝ) (actualFaceNormalProjection x),
      PiLp.norm_sq_eq_of_L2 (fun _ : Ix4=>ℝ) x]
    apply Finset.sum_le_sum
    intro i _
    rw [actualFaceNormalProjection_read]
    by_cases h : i=0 ∨ i=1 <;> simp [h,sq_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp p

theorem actualFaceTangentialProjection_norm_le (x : SpaceTimeModel) :
    ‖x-actualFaceNormalProjection x‖≤‖x‖ := by
  have p : ‖x-actualFaceNormalProjection x‖^2≤‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Ix4=>ℝ) (x-actualFaceNormalProjection x),
      PiLp.norm_sq_eq_of_L2 (fun _ : Ix4=>ℝ) x]
    apply Finset.sum_le_sum
    intro i _
    change ‖x i-actualFaceNormalProjection x i‖^2≤‖x i‖^2
    rw [actualFaceNormalProjection_read]
    by_cases h : i=0 ∨ i=1 <;> simp [h,sq_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp p

theorem actualFaceNormalRadius_le_distance_from_axis (p x : SpaceTimeModel)
    (hp : actualGraphNormalRadius p=0) :
    actualGraphNormalRadius x≤‖x-p‖ := by
  have z : actualFaceNormalProjection p=0 := by
    apply norm_eq_zero.mp
    rwa [actualFaceNormalProjection_norm]
  rw [←actualFaceNormalProjection_norm]
  have H := actualFaceNormalProjection_norm_le (x-p)
  rwa [map_sub,z,sub_zero] at H

theorem actualFaceTangentialProjection_retains_axis_centered_ball
    (p : SpaceTimeModel) (R : ℝ) (hp : actualGraphNormalRadius p=0) :
    ∀ x∈closedBall p R,x-actualFaceNormalProjection x∈closedBall p R := by
  intro x hx
  have z : actualFaceNormalProjection p=0 := by
    apply norm_eq_zero.mp
    rwa [actualFaceNormalProjection_norm]
  have e : x-actualFaceNormalProjection x-p=(x-p)-actualFaceNormalProjection (x-p) := by
    rw [map_sub,z,sub_zero]
    abel
  rw [mem_closedBall,dist_eq_norm,e]
  exact (actualFaceTangentialProjection_norm_le (x-p)).trans (by rwa [mem_closedBall,dist_eq_norm] at hx)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceNormalProjection_norm_le
#print axioms EMClassification.Tod4.actualFaceTangentialProjection_norm_le
#print axioms EMClassification.Tod4.actualFaceNormalRadius_le_distance_from_axis
#print axioms EMClassification.Tod4.actualFaceTangentialProjection_retains_axis_centered_ball
