import TOD6_HORIZON_GENERATOR_WRITTEN_TUBE_CLOCK_ORIENTATION

open Set
namespace EMClassification

/-- At any point of the same written tube, decompose the actual lifted
    velocity into the longitudinal, screen and radial slots. The exact
    Gauss cross terms show s' > 0 without bounding the radial velocity. -/
theorem horizon_actual_lift_longitudinal_velocity_positive
    {G : Cov2} {O : Set SpaceTimeModel} {T : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O T) {x : SpaceTimeModel} (hx : x ∈ O)
    (N U B : SpaceTimeModel) (s' r' a : ℝ)
    (hN : chartB G x N N = 0) (hNU : chartB G x N U = a)
    (hNB : chartB G x N B = 0) (ha : 0 < a)
    (hPast : 0 < chartB G x N (T x))
    (hFuture : ChartTimelike G T x (s' • U+B+r' • N)) :
    0 < s' := by
  apply horizon_generator_written_tube_time_orientation C hx N _ hN hPast hFuture a s' ha
  rw [map_add,map_add,map_smul,map_smul,hNU,hNB,hN]
  simp only [smul_eq_mul,mul_zero,add_zero,mul_comm]

end EMClassification
#print axioms EMClassification.horizon_actual_lift_longitudinal_velocity_positive