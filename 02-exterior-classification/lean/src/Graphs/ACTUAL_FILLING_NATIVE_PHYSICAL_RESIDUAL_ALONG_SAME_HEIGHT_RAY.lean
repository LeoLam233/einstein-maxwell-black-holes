import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_REGISTERED_RAY_DIV_EXACT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HEIGHT_PARTIAL_SAME_WRITTEN_CURRENT_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_PHYSICAL_HEIGHT_SLOPE_RAY_R3

/-! Convert the actual height partial derivative from the physical
metric/slope family, before importing any Banach-space derivative
or a separate linearized solution. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix Metric MeasureTheory
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 2300000 in
theorem actualFilling_physical_height_ray_residual_derivative_same_current
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w V U : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w)
    (VC : ContMDiff CutModel 𝓘(ℝ) 2 V) (UC : ContMDiff CutModel 𝓘(ℝ) 2 U)
    (S : ActualFillingC2RegisteredGraphData A) (R : ℝ→ActualFillingC2RegisteredGraphData A)
    (sameU : S.slope=actualFillingNativeGraphSlope A U)
    (fields : ∀ᶠ t : ℝ in 𝓝 0,(R t).G=S.G ∧ (R t).read=S.read ∧
      (R t).slope=actualFillingNativeGraphSlope A (fun x=>U x+t*V x))
    (read : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (S.read p y)).2=y)
    (sameH : ∀ p y,y∈(A.chart p).target→H.metric p y=
      actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (S.G p (S.read p y))
        (WithLp.toLp 2 (S.slope p (S.read p y)))))
    (sameW : ∀ p y,y∈(A.chart p).target→w ((A.chart p).symm y)=
      Real.sqrt (H.metric p y).det/Real.sqrt (A.metric p y).det*
        (stationaryGraphPressure (S.G p) (S.slope p) (S.read p y))⁻¹)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    let C := actualFillingNativeC2LinearCurrent A H HC he TC w V W VC
    HasDerivAt (fun t=>(R t).residual ((A.chart p).symm y)) (C.writtenDiv p y) 0 := by
  intro C
  have h := actualFilling_native_height_derivative_equals_same_weighted_linear_current A H HC he TC
    w V W VC S read sameH sameW p y Y
  apply h.congr_of_eventuallyEq
  filter_upwards [fields] with t F
  apply actualFilling_same_registered_height_ray_has_original_divergence A (R t)
    (S.G p) (S.slope p) (actualFillingNativeGraphSlope A V p) (S.read p) p y Y t
    (congrFun F.1 p) (congrFun F.2.1 p)
  filter_upwards [(A.chart p).open_target.eventually_mem Y] with x X
  funext i
  rw [F.2.2,sameU]
  exact actualFilling_written_slope_ray_from_same_two_physical_heights A U V S.read read
    (fun q=>actualFilling_written_scalar_C2_on_same_chart (A.chart q) (he q) U UC)
    (fun q=>actualFilling_written_scalar_C2_on_same_chart (A.chart q) (he q) V VC) p x X t i

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_height_ray_residual_derivative_same_current
