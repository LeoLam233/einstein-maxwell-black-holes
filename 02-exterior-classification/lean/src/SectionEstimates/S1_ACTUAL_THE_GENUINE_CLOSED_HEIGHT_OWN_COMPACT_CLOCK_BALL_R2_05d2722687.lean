import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
namespace EMClassification.Tod4
open Set Function Filter Topology Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 4500000 in
/-- The original weak height, continuous on its own closed visible
screen, has a two-sided constant vertical buffer inside the very
compact working ball of its metric and second clock. This includes
a collapsed natural edge; no extension of the old height beyond
the true closed screen is used. -/
theorem actualS1_the_same_continuous_closed_screen_pays_uniform_positive_vertical_room_inside_its_own_real_clock_ball
    (C : Set SpaceModel) (s : SpaceModel→ℝ) (x : SpaceModel) (X : x∈C)
    (sC : ContinuousOn s C) (r : ℝ) (r₀ : 0<r) :
    ∃ a>0,∀ y∈ball x a∩C,∀ t : ℝ,|t-s y|≤r/2→
      (t,y)∈closedBall ((s x,x):(ℝ×SpaceModel)) r := by
  let j (y : SpaceModel) : (ℝ×SpaceModel) := (s y,y)
  have jC : ContinuousWithinAt j C x := (sC x X).prodMk continuousAt_id.continuousWithinAt
  have h := jC.tendsto (ball_mem_nhds (j x) (show 0<r/2 by positivity))
  have h' : ∀ᶠ y in 𝓝 x,y∈C→j y∈ball (j x) (r/2) :=
    eventually_nhdsWithin_iff.mp h
  obtain ⟨a,a₀,ab⟩ := Metric.mem_nhds_iff.mp h'
  refine ⟨a,a₀,?_⟩
  intro y Y t T
  have D : dist ((t,y):(ℝ×SpaceModel)) (j y)=|t-s y| := by
    rw [dist_eq_norm,show ((t,y):(ℝ×SpaceModel))-j y=(t-s y,0) by simp [j],
      Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
  have E : dist (j y) (j x)<r/2 := mem_ball.mp (ab Y.1 Y.2)
  apply mem_closedBall.mpr
  calc
    dist ((t,y):(ℝ×SpaceModel)) (j x)
        ≤dist ((t,y):(ℝ×SpaceModel)) (j y)+dist (j y) (j x) := dist_triangle _ _ _
    _≤r/2+r/2 := add_le_add (D.symm ▸ T) E.le
    _=r := by ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_continuous_closed_screen_pays_uniform_positive_vertical_room_inside_its_own_real_clock_ball
