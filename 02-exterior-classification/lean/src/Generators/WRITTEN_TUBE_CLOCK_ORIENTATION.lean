import GEODESIC_ACTUAL_CHART_CONE_R2

open Set
namespace EMClassification
noncomputable section

/-- The unchanged null cross coefficient gives the sign of the original
tube coordinate clock for any future timelike lifted velocity. -/
theorem horizon_generator_written_tube_time_orientation
    {G : Cov2} {O : Set SpaceTimeModel} {T : SpaceTimeModel → SpaceTimeModel}
    (C : ChartCone G O T) {x : SpaceTimeModel} (hx : x ∈ O)
    (N v : SpaceTimeModel) (hn : chartB G x N N = 0)
    (hp : 0 < chartB G x N (T x))
    (hv : ChartTimelike G T x v)
    (a s' : ℝ) (ha : 0 < a)
    (hCross : chartB G x N v = a * s') :
    0 < s' := by
  have hFuture : ChartCausal G T x (-N) := by
    constructor
    · simp only [map_neg,neg_apply,neg_neg,hn,le_refl]
    · rw [map_neg,neg_apply]
      exact neg_lt_zero.mpr hp
  have hh := C.future_pair hx hFuture hv
  rw [map_neg,neg_apply,hCross] at hh
  by_contra! hs
  have hh' := mul_nonpos_of_nonneg_of_nonpos ha.le hs
  linarith only [hh,hh']

end
end EMClassification
#print axioms EMClassification.horizon_generator_written_tube_time_orientation