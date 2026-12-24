import TOD4_ACTUAL_DUAL_CHART_R6
import GEODESIC_ACTUAL_CHART_CONE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

/-- The true chart-transition derivative moves exactly the original
time vector and hence the same future cone; no new local time
orientation is introduced at an overlap. -/
theorem actualS1_written_time_transforms_by_native_jacobian
    (V : ∀ y : M,TVec y) {p q x : M}
    (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source) :
    actualTransitionJacobian p q x (writtenTime V p (extChartAt STModel p x)) =
      writtenTime V q (extChartAt STModel q x) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  have E : writtenTime V p (e x)=mfderiv STModel STModel e x (V x) := by
    change mfderiv STModel STModel e (e.symm (e x)) (V (e.symm (e x)))=_
    rw [e.left_inv P]
  have F : writtenTime V q (f x)=mfderiv STModel STModel f x (V x) := by
    change mfderiv STModel STModel f (f.symm (f x)) (V (f.symm (f x)))=_
    rw [f.left_inv Q]
  let W : SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x (V x)
  have Eq : writtenTime V p (e x)=W := E
  let Y : TVec x→L[ℝ]SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) f x
  let Z : SpaceTimeModel→L[ℝ]TVec x := mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e x)
  have T : actualTransitionJacobian p q x W=Y (Z W) := actualTransitionJacobian_eval P Q W
  have I : Z W=V x := physicalTangent_chart_right_inverse_at_source p x P (V x)
  have R : Y (V x)=writtenTime V q (f x) := F.symm
  exact (congrArg (actualTransitionJacobian p q x) Eq).trans (T.trans ((congrArg Y I).trans R))

theorem actualS1_native_jacobian_transports_true_future_cone
    (g : MetricField M) (V : ∀ y : M,TVec y) {p q x : M}
    (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source)
    (u : SpaceTimeModel) :
    ChartCausal (coordTensor g p) (writtenTime V p) (extChartAt STModel p x) u ↔
      ChartCausal (coordTensor g q) (writtenTime V q) (extChartAt STModel q x)
        (actualTransitionJacobian p q x u) := by
  unfold ChartCausal
  rw [←actualS1_written_time_transforms_by_native_jacobian V P Q,
    actualTensor_transition_pair g P Q u u,
    actualTensor_transition_pair g P Q u (writtenTime V p (extChartAt STModel p x))]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_written_time_transforms_by_native_jacobian
#print axioms EMClassification.Tod4.actualS1_native_jacobian_transports_true_future_cone