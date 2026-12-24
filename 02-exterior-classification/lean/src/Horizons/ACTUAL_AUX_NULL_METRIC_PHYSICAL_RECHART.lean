import TOD6_HORIZON_ACTUAL_UNIT_AUX_NULL_SPRAY_SMOOTH_R6
import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_SMOOTH_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_PHASE_CHARTS_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.originalAuxiliaryNullMetric
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (p : M) (z : SpaceTimeModel) : ChartBilinear :=
  horizon_auxiliary_observer_form (chartB (coordTensor H.g p) z) (writtenTime O p z)

/-- Both written auxiliary norms belong to the same physical
observer and original spacetime metric, including the time slot. -/
theorem ClassificationInput.original_auxiliary_null_metric_rechart
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (p j y : M) (hp : y ∈ (extChartAt STModel p).source)
    (hj : y ∈ (extChartAt STModel j).source) (u v : SpaceTimeModel) :
    let z := extChartAt STModel p y
    let f := H.rechart p j
    let J := fderiv ℝ f z
    H.originalAuxiliaryNullMetric O j (f z) (J u) (J v) =
      H.originalAuxiliaryNullMetric O p z u v := by
  dsimp only
  let z := extChartAt STModel p y
  let f := H.rechart p j
  let J := fderiv ℝ f z
  have hY : f z = extChartAt STModel j y := H.rechart_val hp j
  have hI := H.rechart_iso hp hj
  have hM : ∀ u v, chartB (coordTensor H.g j) (f z) (J u) (J v) =
      chartB (coordTensor H.g p) z u v := hI.pair
  have hT : J (writtenTime O p z) = writtenTime O j (f z) := by
    have hpO : writtenTime O p z = chartForward p y (O y) := by
      change chartForward p ((extChartAt STModel p).symm z) (O ((extChartAt STModel p).symm z)) = _
      rw [(extChartAt STModel p).left_inv hp]
    have hjO : writtenTime O j (extChartAt STModel j y) = chartForward j y (O y) := by
      change chartForward j ((extChartAt STModel j).symm (extChartAt STModel j y))
        (O ((extChartAt STModel j).symm (extChartAt STModel j y))) = _
      rw [(extChartAt STModel j).left_inv hj]
    rw [hY,hpO,hjO]
    exact H.rechart_deriv hp hj (O y)
  unfold originalAuxiliaryNullMetric
  change horizon_auxiliary_observer_form (chartB (coordTensor H.g j) (f z))
    (writtenTime O j (f z)) (J u) (J v) = _
  rw [← hT]
  exact horizon_auxiliary_observer_form_same_tensor _ _ J _ hM u v

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_auxiliary_null_metric_rechart