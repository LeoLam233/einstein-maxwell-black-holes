import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_AFFINE_SEGMENT_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Near the true terminal event, affine restriction has arbitrarily
small initial velocity without changing the physical terminal event. -/
theorem actual_radial_segment_small_initial_velocity
    (q : ℝ → GeodesicState) (z : SpaceTimeModel) (r ρ δ : ℝ)
    (hδ : 0 < δ) (hq : ContinuousAt q r) (hz : (q r).1 ∈ ball z ρ) :
    ∀ᶠ a in 𝓝 r, (q a).1 ∈ ball z ρ ∧
      ‖(geodesicStateScale (r-a) (q a)).2‖ < δ := by
  have h₁ := hq.fst.eventually ((isOpen_ball : IsOpen (ball z ρ)).mem_nhds hz)
  have h₂ : ContinuousAt (fun a : ℝ => ‖(r-a) • (q a).2‖) r :=
    ((continuousAt_const.sub continuousAt_id).smul hq.snd).norm
  have h₂' : ‖(r-r) • (q r).2‖ < δ := by simpa using hδ
  have h₃ := h₂.eventually (Iio_mem_nhds h₂')
  exact h₁.and h₃

end
end EMClassification
#print axioms EMClassification.actual_radial_segment_small_initial_velocity