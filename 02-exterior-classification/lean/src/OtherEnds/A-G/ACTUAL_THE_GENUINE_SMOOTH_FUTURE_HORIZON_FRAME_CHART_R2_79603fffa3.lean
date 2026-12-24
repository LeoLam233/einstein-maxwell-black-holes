import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_OPERATOR_CONTINUOUS
import TOD6_OTHER_END_ACTUAL_COMPACT_ORIGINAL_RADIAL_SCREEN_CLOCKS_HAVE_A_SINGLE_STRICT_POSITIVE_PHYSICAL_COEFFICIENT_READ_FROM_THE_SAME_TIMELIKE_OBSERVER_R3
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_negative_metric_dual_of_a_genuine_smooth_observer_is_smooth_in_every_frame_chart
    (H:ClassificationInput (M:=M) (S:=S)) (W:(q:M)→TVec q)
    (hW:∀ p:M,∀ z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) z) :
    let lam:=fun q:M => -(H.g q (W q))
    ∀ p:M,∀ z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam p) z := by
  dsimp only
  let lam:=fun q:M => -(H.g q (W q))
  intro p z hz
  let e:=extChartAt STModel p
  let B:=chartB (coordTensor H.g p)
  have hRead (q:M) (hq:q∈e.source) (u:SpaceTimeModel) :
      horizonFrameWrittenCovector lam p (e q) u= -(B (e q) (chartForward p q (W q)) u) := by
    have hh:=horizon_frame_written_covector_physical_read lam p q hq (chartBackward p q u)
    rw [chartForward_backward p q hq u] at hh
    rw [hh]
    change -(H.g q (W q) (chartBackward p q u))= -(chartB (coordTensor H.g p) (e q) _ _)
    rw [chartB_read_at_source H.g p q hq,chartBackward_forward p q hq (W q)]
  have hEq (v:SpaceTimeModel) (hv:v∈e.target) :
      horizonFrameWrittenCovector lam p v= -(B v (writtenTime W p v)) := by
    apply ContinuousLinearMap.ext
    intro u
    have hh:=hRead (e.symm v) (e.map_target hv) u
    rw [e.right_inv hv] at hh
    exact hh
  have hB:ContDiffAt ℝ ∞ B z :=
    (actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
  apply ((hB.clm_apply (hW p z hz)).neg).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with v hv
  exact hEq v hv

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_negative_metric_dual_of_a_genuine_smooth_observer_is_smooth_in_every_frame_chart
