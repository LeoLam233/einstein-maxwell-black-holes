import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

namespace EMClassification.Tod4
open Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped ContDiff

/-- At the center of the fixed comparison wall, zero spatial differential
identifies its original covector, pressure and observer with those of the
matched physical time in the very same receiving room. This is an equality
for the original metric, not a new unit normalization of the graph normal. -/
theorem c30rTod5_the_zero_slope_of_the_true_fixed_logarithmic_wall_keeps_the_original_matched_time_observer
    (G : Cov2) (w : SpaceModel → ℝ) (c : ℝ) (z : SpaceTimeModel)
    (d : DifferentiableAt ℝ w (actualAxisRepack z).2)
    (zero : fderiv ℝ w (actualAxisRepack z).2 = 0) :
    let θ := c30rTod5TrueComparisonClock w c
    graphActualClockCovector θ z = graphActualClockCovector (axisRead 0) z ∧
    graphActualClockSquare G θ z = graphActualClockSquare G (axisRead 0) z ∧
    graphActualTemporalObserver G θ z = graphActualTemporalObserver G (axisRead 0) z := by
  intro θ
  let w₀ : SpaceModel → ℝ := fun _ => 0
  let θ₀ := c30rTod5TrueComparisonClock w₀ c
  have d₀ : DifferentiableAt ℝ w₀ (actualAxisRepack z).2 := differentiableAt_const 0
  have zero₀ : fderiv ℝ w₀ (actualAxisRepack z).2 = 0 := by
    change fderiv ℝ (Function.const SpaceModel (0 : ℝ)) (actualAxisRepack z).2 = 0
    rw [fderiv_const] <;> rfl
  have con : graphActualClockCovector θ z = graphActualClockCovector θ₀ z := by
    change graphActualClockCovector (c30rTod5TrueComparisonClock w c) z =
      graphActualClockCovector (c30rTod5TrueComparisonClock w₀ c) z
    rw [c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c z d,
      c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w₀ c z d₀, zero, zero₀]
  have origin : θ₀ = fun x => axisRead (0 : Ix4) x + c := by
    funext x
    simp only [θ₀, w₀, c30rTod5TrueComparisonClock, sub_zero]
  have base : graphActualClockCovector θ₀ z = graphActualClockCovector (axisRead 0) z := by
    unfold graphActualClockCovector chartPartial
    rw [origin, ((axisRead (0 : Ix4)).hasFDerivAt.add_const c).fderiv, ContinuousLinearMap.fderiv]
  have eq := con.trans base
  have sq : graphActualClockSquare G θ z = graphActualClockSquare G (axisRead 0) z := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [eq]
  refine ⟨eq, sq, ?_⟩
  unfold graphActualTemporalObserver graphActualClockGradient
  rw [sq, eq]

/-- In the already registered old graph, the same zero wall derivative changes
neither its actual Gram/pressure nor the measured normal angle when the weight
on the retained compact core is written with zero comparison height. -/
theorem c30rTod5_the_same_actual_old_normal_keeps_its_fixed_rim_angle_when_the_true_wall_slope_is_zero
    {B : Type*} [TopologicalSpace B] {A : ActualSpatialMetricAtlas B}
    (R : ActualFillingC2RegisteredGraphData A) (w : B → ℝ) (p : B) (y : SpaceModel)
    (read : (actualAxisRepack (R.read p y)).2 = y)
    (zero : fderiv ℝ (w ∘ (A.chart p).symm) y = 0) :
    R.writtenFixedComparisonAngle w p y = R.writtenFixedComparisonAngle (fun _ => 0) p y := by
  have slope : actualFillingNativeGraphSlope A w p (R.read p y) =
      actualFillingNativeGraphSlope A (fun _ => 0) p (R.read p y) := by
    funext i
    change fderiv ℝ (w ∘ (A.chart p).symm) ((actualAxisRepack (R.read p y)).2) (endUnitAxis i) =
      fderiv ℝ (Function.const SpaceModel (0 : ℝ)) ((actualAxisRepack (R.read p y)).2) (endUnitAxis i)
    rw [read, zero, fderiv_const] <;> rfl
  unfold ActualFillingC2RegisteredGraphData.writtenFixedComparisonAngle
  rw [slope]

end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_zero_slope_of_the_true_fixed_logarithmic_wall_keeps_the_original_matched_time_observer
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_old_normal_keeps_its_fixed_rim_angle_when_the_true_wall_slope_is_zero
