import TOD4_TOD5_S1_ACTUAL_ORIGINAL_NORMALIZED_VERTICAL_ARC_DERIVATIVE_READS_IN_EITHER_TRUE_SAME_SOURCE_INVERSE_CHART
import TOD4_S1_ACTUAL_ORIGINAL_SIDE_VERTICAL_WEAK_GRAPH_R2
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A real future timelike vertical, already read in one actual
native room, is read in any original old-cut room with the same
physical velocity and future direction. This is the crossing
hypothesis for the retained old P/F pair, independently of how
the first temporal chart was chosen. -/
theorem ClassificationInput.actualS1_true_future_vertical_reads_future_timelike_derivative_in_every_old_cut_native_room
    (H : ClassificationInput (M:=M) (S:=S))
    (c : ℝ→M) (s : ℝ) (C : ContinuousAt c s) (p q : M)
    (P : c s∈(extChartAt STModel p).source) (Q : c s∈(extChartAt STModel q).source)
    (v : SpaceTimeModel) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    HasDerivAt (e∘c) v s →
    ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) (e (c s)) v →
    ∃ w : SpaceTimeModel, HasDerivAt (f∘c) w s ∧
      ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q) (f (c s)) w := by
  intro e f D T
  let x := c s
  let u := chartBackward p x v
  let w := chartForward q x u
  let r := H.rechart p q
  have rD : DifferentiableAt ℝ r (e x) := by
    apply (H.actual_rechart_smooth_on_original_overlap p q (e.map_source P) ?_).differentiableAt (by simp)
    rwa [e.left_inv P]
  have rv : fderiv ℝ r (e x) v=w := by
    have J := H.rechart_deriv P Q u
    rwa [chartForward_backward p x P v] at J
  have A := rD.hasFDerivAt.comp_hasDerivAt s D
  have E : (f∘c)=ᶠ[𝓝 s] r∘e∘c := by
    filter_upwards [C.tendsto.eventually ((isOpen_extChartAt_source p).eventually_mem P)] with t T'
    exact (H.rechart_val T' q).symm
  refine ⟨w,rv ▸ A.congr_of_eventuallyEq (by simpa only [Function.comp_assoc] using E),?_⟩
  have future : FutureTimelike H.g H.timeDirection x u := by
    unfold ChartTimelike at T
    rw [chartB_read_at_source H.g p x P,chartB_read_time H.g H.timeDirection p x P] at T
    exact T
  unfold ChartTimelike
  rw [chartB_read_at_source H.g q x Q,chartB_read_time H.g H.timeDirection q x Q]
  change H.g x (chartBackward q x w) (chartBackward q x w)<0 ∧
    H.g x (chartBackward q x w) (H.timeDirection x)<0
  rw [show chartBackward q x w=u from chartBackward_forward q x Q u]
  exact future

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_future_vertical_reads_future_timelike_derivative_in_every_old_cut_native_room

