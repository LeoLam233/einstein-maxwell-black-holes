import TOD6_HORIZON_GENERATOR_ACTUAL_OBSERVER_NORMALIZATION

open scoped ContDiff
namespace EMClassification
noncomputable section

/-- The same observer removes every choice of positive null representative.
This is the exact compatibility used on overlaps of the original sheets. -/
theorem horizon_observer_normalized_same_radical
    (B : ChartBilinear) (K U : SpaceTimeModel) (a : ℝ) (ha : a ≠ 0)
    (hU : B K U ≠ 0) :
    horizonObserverNormalize B (a • K) U = horizonObserverNormalize B K U := by
  unfold horizonObserverNormalize
  rw [map_smul,smul_apply,smul_eq_mul,smul_smul]
  congr 1
  field_simp

/-- The actual normalized radical (not its arbitrary local scale) is
transported by each metric tangent frame change. -/
theorem horizon_observer_normalized_metric_change
    (B D : ChartBilinear) (A : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (K U : SpaceTimeModel) (h : B K U = D (A K) (A U)) :
    A (horizonObserverNormalize B K U) = horizonObserverNormalize D (A K) (A U) := by
  unfold horizonObserverNormalize
  rw [map_smul,h]

end
end EMClassification
#print axioms EMClassification.horizon_observer_normalized_same_radical
#print axioms EMClassification.horizon_observer_normalized_metric_change