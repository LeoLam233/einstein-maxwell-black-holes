import TOD6_ACTUAL_HORIZON_SIGNED_WEIGHT_ON_RECTANGLE_R2

open Set Metric Function
open scoped ContDiff
namespace EMClassification
noncomputable section

/-- The weight recovered from the actual signed identity on the
central slice is continuous, without taking the weight as data. -/
theorem horizon_parameter_weight_continuous
    (κ Δ : SpaceModel → ℝ) {r : ℝ} (w : LabelPlane → ℝ)
    (hκ : ContinuousOn (fun y => κ (rayParameterFrame (0,y))) (closedBall (0 : LabelPlane) r))
    (hΔ : ContinuousOn (fun y => Δ (rayParameterFrame (0,y))) (closedBall (0 : LabelPlane) r))
    (hN : ∀ y ∈ closedBall (0 : LabelPlane) r, κ (rayParameterFrame (0,y)) ≠ 0)
    (hEq : ∀ y ∈ closedBall (0 : LabelPlane) r,
      (|κ (rayParameterFrame (0,y))| / κ (rayParameterFrame (0,y))) *
        Real.sqrt (Δ (rayParameterFrame (0,y))) = w y) :
    ContinuousOn w (closedBall (0 : LabelPlane) r) := by
  have hA : ContinuousOn (fun y => |κ (rayParameterFrame (0,y))|)
      (closedBall (0 : LabelPlane) r) :=
    continuous_abs.comp_continuousOn hκ
  have hB : ContinuousOn (fun y => Real.sqrt (Δ (rayParameterFrame (0,y))))
      (closedBall (0 : LabelPlane) r) :=
    Real.continuous_sqrt.comp_continuousOn hΔ
  exact ((hA.div hκ hN).mul hB).congr (fun y hy => (hEq y hy).symm)

end
end EMClassification
#print axioms EMClassification.horizon_parameter_weight_continuous