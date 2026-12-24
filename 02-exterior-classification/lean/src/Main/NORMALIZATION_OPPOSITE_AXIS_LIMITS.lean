import NORMALIZATION_ZERO_LORENTZ_SKEW_R5
import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem killingTail_flatPair_self_continuous :
    Continuous (fun z : SpaceTimeModel => killingTailFlatPair z z) := by
  unfold killingTailFlatPair
  refine (((axisRead 0).continuous.mul (axisRead 0).continuous).neg).add ?_
  exact continuous_finsetSum _ fun i _ =>
    (axisRead i.succ).continuous.mul (axisRead i.succ).continuous

theorem killingTail_weakFuture_closed :
    IsClosed {z : SpaceTimeModel | killingTailWeakFuture z} :=
  (isClosed_le continuous_const (axisRead 0).continuous).inter
    (isClosed_le killingTail_flatPair_self_continuous continuous_const)

/-- Once the actual radial Killing transport supplies the opposite
limits along spatial axes, closedness of the same frame's future
cone forces the Lorentz-skew rotation/boost limit to vanish. -/
theorem killingTail_opposite_axis_limits_zero (L : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (hSkew : ∀ v w, killingTailFlatPair (L v) w + killingTailFlatPair v (L w) = 0)
    (X Y : Fin 3 → ℝ → SpaceTimeModel)
    (hX : ∀ i, Tendsto (X i) atTop (𝓝 (L (eAxis i.succ))))
    (hY : ∀ i, Tendsto (Y i) atTop (𝓝 (-L (eAxis i.succ))))
    (hXF : ∀ i, ∀ᶠ r in atTop, killingTailWeakFuture (X i r))
    (hYF : ∀ i, ∀ᶠ r in atTop, killingTailWeakFuture (Y i r)) :
    L = 0 := by
  apply killingTail_skew_spatial_zero L hSkew
  intro i
  exact killingTail_opposite_future_zero
    (killingTail_weakFuture_closed.mem_of_tendsto (hX i) (hXF i))
    (killingTail_weakFuture_closed.mem_of_tendsto (hY i) (hYF i))

end
end EMClassification
#print axioms EMClassification.killingTail_weakFuture_closed
#print axioms EMClassification.killingTail_opposite_axis_limits_zero
