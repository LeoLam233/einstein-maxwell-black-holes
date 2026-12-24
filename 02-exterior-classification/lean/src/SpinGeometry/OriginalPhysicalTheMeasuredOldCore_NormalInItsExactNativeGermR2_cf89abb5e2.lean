import C30RTod5TheMeasuredPhysicalAngleInEachBufferedRegionPaysTheSameNativeObserverRoomsR4
import C30RSeatSpin.OriginalPhysicalTheRetainedWallAtZeroSlopePaysTheSameNativeTimeAngleOfTheOldPhysicalGraphR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SwitchedFlux Tod3.SpinWeak
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 0 in
/-- The written normal angle controlled on the actual retained page is the
original maximal observation on the moving graph in the genuine quotient
room. The actual quotient height and the finite solver height agree on an
open spatial germ, and all four native metric columns agree along its time
tube. No separate first jet of the quotient height is an input. -/
theorem c30rTod5_the_measured_old_core_angle_is_the_actual_original_moving_angle_on_the_exact_same_height_and_metric_germ
    {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
    [IsManifold CutModel ∞ B] [CompactSpace B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (u : B → ℝ)
    (UC : ∀ p, ContDiffOn ℝ 2 (u ∘ (A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (p : B) (O : Set SpaceModel) (Oo : IsOpen O) (Ot : O ⊆ (A.chart p).target)
    (h : SpaceModel → ℝ) (G : Cov2)
    (sameHeight : EqOn h (u ∘ (A.chart p).symm) O)
    (sameMetric : ∀ y ∈ O, ∀ a : ℝ,
      (F.nativeSharp s).metricAt 0 p (actualAxisRepack.symm (a, y)) = G (actualAxisRepack.symm (a, y)))
    (y : SpaceModel) (hy : y ∈ O) :
    let R := (F.nativeSharp s).registerSameHeight 0 u UC P
    let q := (A.chart p).symm y
    let z := actualGraphTiltedRepackImmersion h y
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z
    R.writtenFixedComparisonAngle (fun _ => 0) q (A.chart q q) =
      -chartB G z n (graphActualTemporalObserver G (axisRead 0) z) := by
  intro R q z n
  let h₀ := u ∘ (A.chart p).symm
  let G₀ := (F.nativeSharp s).metricAt 0 p
  let w : SpaceModel → ℝ := Function.const SpaceModel 0
  let θ := c30rTod5TrueComparisonClock w 0
  have germ : h =ᶠ[𝓝 y] h₀ := (Oo.eventually_mem hy).mono sameHeight
  have dy : fderiv ℝ h y = fderiv ℝ h₀ y := germ.fderiv_eq
  have zy : (actualAxisRepack z).2 = y := by
    change (actualAxisRepack (actualAxisRepack.symm (h y, y))).2 = y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have dz : actualGraphVerticalPhysicalSlope h₀ z = actualGraphVerticalPhysicalSlope h z := by
    funext i
    change (actualGraphFullJetDisplay h₀ (actualAxisRepack z).2).2.2 i =
      (actualGraphFullJetDisplay h (actualAxisRepack z).2).2.2 i
    rw [zy, actualGraph_same_regraph_actual_slope_in_Appendix_axis,
      actualGraph_same_regraph_actual_slope_in_Appendix_axis, dy]
  have g : G₀ z = G z := sameMetric y hy (h y)
  have normal : stationaryGraphNormalCoord G₀ (actualGraphVerticalPhysicalSlope h₀) z = n := by
    unfold n stationaryGraphNormalCoord stationaryGraphPressure
    rw [g, dz]
  have dw : DifferentiableAt ℝ w (actualAxisRepack z).2 := differentiableAt_const 0
  have zw : fderiv ℝ w (actualAxisRepack z).2 = 0 := by
    change fderiv ℝ (Function.const SpaceModel (0 : ℝ)) (actualAxisRepack z).2 = 0
    rw [fderiv_const] <;> rfl
  have readObserver := (c30rTod5_the_zero_slope_of_the_true_fixed_logarithmic_wall_keeps_the_original_matched_time_observer
    G₀ w 0 z dw zw).2.2
  have obs : graphActualTemporalObserver G₀ θ z = graphActualTemporalObserver G (axisRead 0) z := by
    change graphActualTemporalObserver G₀ (c30rTod5TrueComparisonClock w 0) z = _
    rw [readObserver]
    unfold graphActualTemporalObserver graphActualClockSquare graphActualClockGradient
    rw [g]
  have b := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    A F s u (fun _ : B => 0) UC (fun _ => contDiffOn_const) P p y (Ot hy) (h y) 0
  change R.writtenFixedComparisonAngle (fun _ => 0) q (A.chart q q) =
    -chartB G₀ z (stationaryGraphNormalCoord G₀ (actualGraphVerticalPhysicalSlope h₀) z)
      (graphActualTemporalObserver G₀ θ z) at b
  rw [b, normal, obs, chartB_eval, chartB_eval, g]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_measured_old_core_angle_is_the_actual_original_moving_angle_on_the_exact_same_height_and_metric_germ
