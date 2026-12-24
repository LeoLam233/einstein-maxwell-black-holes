import TOD4_S1_ACTUAL_ROUGH_CURVE_TRUE_AUXILIARY_SPEED_RECHART
import GEODESIC_ACTUAL_CHART_CONE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Passing to an actual normal room does not change the old
rough arc or its future causal derivative: both read through
the same original rechart isometry and observer column. -/
theorem ClassificationInput.actualS1_same_rough_curve_original_future_derivative_recharts
    (H : ClassificationInput (M:=M) (S:=S)) (p q : M) (b : ℝ→M) (t : ℝ)
    (bt : ContinuousAt b t)
    (P : b t∈(extChartAt STModel p).source) (Q : b t∈(extChartAt STModel q).source)
    (D : DifferentiableAt ℝ ((extChartAt STModel p)∘b) t)
    (C : ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p)
      (extChartAt STModel p (b t)) (deriv ((extChartAt STModel p)∘b) t)) :
    DifferentiableAt ℝ ((extChartAt STModel q)∘b) t ∧
      ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q)
        (extChartAt STModel q (b t)) (deriv ((extChartAt STModel q)∘b) t) := by
  let a := extChartAt STModel p (b t)
  let e := extChartAt STModel q (b t)
  let f := H.rechart p q
  let J := fderiv ℝ f a
  let u := deriv ((extChartAt STModel p)∘b) t
  have hD : HasDerivAt ((extChartAt STModel q)∘b) (J u) t :=
    (H.actualS1_same_rough_physical_curve_aux_speed_rechart H.timeDirection p q b t bt P Q D).1
  refine ⟨hD.differentiableAt,?_⟩
  have A : f a=e := H.rechart_val P q
  have I := H.rechart_iso P Q
  have T : J (writtenTime H.timeDirection p a)=writtenTime H.timeDirection q (f a) := by
    have Wp : writtenTime H.timeDirection p a=chartForward p (b t) (H.timeDirection (b t)) := by
      change chartForward p ((extChartAt STModel p).symm (extChartAt STModel p (b t)))
        (H.timeDirection ((extChartAt STModel p).symm (extChartAt STModel p (b t))))=_
      rw [(extChartAt STModel p).left_inv P]
    have Wq : writtenTime H.timeDirection q e=chartForward q (b t) (H.timeDirection (b t)) := by
      change chartForward q ((extChartAt STModel q).symm (extChartAt STModel q (b t)))
        (H.timeDirection ((extChartAt STModel q).symm (extChartAt STModel q (b t))))=_
      rw [(extChartAt STModel q).left_inv Q]
    rw [A,Wp,Wq]
    exact H.rechart_deriv P Q (H.timeDirection (b t))
  change chartB (coordTensor H.g q) e _ _≤0 ∧
    chartB (coordTensor H.g q) e _ (writtenTime H.timeDirection q e)<0
  rw [hD.deriv,←A,←T,I.pair,I.pair]
  exact C

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_curve_original_future_derivative_recharts
