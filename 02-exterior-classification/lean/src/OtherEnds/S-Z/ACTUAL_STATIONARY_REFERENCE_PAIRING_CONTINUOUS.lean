import TOD2_NORM_ACTUAL_KILLING_FLOW_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_LINE_BARRIER
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput

theorem actual_stationary_reference_pairing_continuous (H : ClassificationInput (M:=M) (S:=S)) :
    Continuous (fun x => H.g x (H.T x) (H.timeDirection x)) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  let e := extChartAt STModel p
  let z := e p
  let V := normWrittenFlowV (H.normWrittenOriginalFlow p)
  let W := fun z : SpaceTimeModel => chartForward p (e.symm z) (H.timeDirection (e.symm z))
  let X := fun x : SpaceTimeModel => chartB (coordTensor H.g p) x (V x) (W x)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hp
  have hAz : ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) z :=
    ((actualChartB_smooth H.g H.g_smooth p) z hz).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have hj : ContDiffAt ℝ ∞ (fun x : SpaceTimeModel => ((0:ℝ),x)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have hv : ContDiffAt ℝ ∞ V z := by
    have hF : ContDiffAt ℝ ∞ (fderiv ℝ (H.normWrittenOriginalFlow p)) (0,z) :=
      (H.norm_original_written_flow_smooth p hz).fderiv_right (by simp)
    exact (hF.comp z hj).clm_apply contDiffAt_const
  have hw : ContinuousAt W z := (H.direction_continuous p).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hz)
  have hx : ContinuousAt X z := ((hAz.clm_apply hv).continuousAt.clm_apply hw)
  have he : ContinuousAt e p :=
    (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  refine (hx.comp he).congr ?_
  filter_upwards [(isOpen_extChartAt_source p).eventually_mem hp] with q hq
  have hRead := H.norm_original_generator_is_same_T p (e.map_source hq)
  have hy := e.left_inv hq
  change X (e q) = H.g q (H.T q) (H.timeDirection q)
  have hvq : V (e q) = chartForward p q (H.T q) := by
    change V (e q) = chartForward p (e.symm (e q)) (H.T (e.symm (e q))) at hRead
    rwa [hy] at hRead
  have hwq : W (e q) = chartForward p q (H.timeDirection q) := by
    change chartForward p (e.symm (e q)) (H.timeDirection (e.symm (e q))) = _
    rw [hy]
  unfold X
  rw [hvq,hwq,chartB_read_at_source H.g p q hq,chartBackward_forward p q hq,chartBackward_forward p q hq]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_stationary_reference_pairing_continuous

