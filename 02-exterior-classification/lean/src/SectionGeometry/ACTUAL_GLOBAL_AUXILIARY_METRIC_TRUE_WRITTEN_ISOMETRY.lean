import TOD4_S1_ACTUAL_TEMPORAL_OBSERVER_AUXILIARY_METRIC_PRODUCTION_R4
import TOD4_S1_ACTUAL_SAME_WIDER_UNIT_PHASE_TRUE_NATIVE_RECHART_R2
import RAY_ACTUAL_PHASE_RECHART_SMOOTH

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.actualS1AuxiliaryWrittenMetric
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (p : M) : Cov2 :=
  Tod4.actualS1AuxiliaryObserverMetric (coordTensor H.g p) (writtenTime V p)

theorem ClassificationInput.actualS1_auxiliary_written_metric_reads_same_original_form
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p : M) (x u v : SpaceTimeModel) :
    chartB (H.actualS1AuxiliaryWrittenMetric V p) x u v=H.originalAuxiliaryNullMetric V p x u v :=
  Tod4.actualS1_auxiliary_observer_metric_has_same_physical_pairings (coordTensor H.g p) (writtenTime V p) x u v

/-- The auxiliary metric used in the exponential smoothing is one
physical tensor, and the original nonlinear chart overlap is an
exact isometry for it on an entire germ, not just at the chart center. -/
theorem ClassificationInput.actualS1_auxiliary_observer_metric_has_true_written_overlap_isometry
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p q y : M) (P : y∈(extChartAt STModel p).source) (Q : y∈(extChartAt STModel q).source) :
    WrittenIsometryAt (H.actualS1AuxiliaryWrittenMetric V p) (H.actualS1AuxiliaryWrittenMetric V q)
      (H.rechart p q) (extChartAt STModel p y) := by
  let e := extChartAt STModel p
  let z := e y
  let φ := H.rechart p q
  have ze : z∈e.target := e.map_source P
  have ce : ContinuousAt e.symm z :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ze)
  have qe : e.symm z∈(extChartAt STModel q).source := by rw [e.left_inv P]; exact Q
  refine ⟨(H.rechart_iso P Q).smooth,?_⟩
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds ze,
    ce.eventually ((isOpen_extChartAt_source q).mem_nhds qe)] with x X Y
  intro u v
  let w := e.symm x
  have W : w∈e.source := e.map_target X
  have eq := H.original_auxiliary_null_metric_rechart V p q w W Y u v
  change H.originalAuxiliaryNullMetric V q (φ (e w))
    (fderiv ℝ φ (e w) u) (fderiv ℝ φ (e w) v)=H.originalAuxiliaryNullMetric V p (e w) u v at eq
  rw [e.right_inv X] at eq
  change chartB (H.actualS1AuxiliaryWrittenMetric V q) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v)=
    chartB (H.actualS1AuxiliaryWrittenMetric V p) x u v
  rw [H.actualS1_auxiliary_written_metric_reads_same_original_form,H.actualS1_auxiliary_written_metric_reads_same_original_form]
  exact eq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_written_metric_reads_same_original_form
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_observer_metric_has_true_written_overlap_isometry
