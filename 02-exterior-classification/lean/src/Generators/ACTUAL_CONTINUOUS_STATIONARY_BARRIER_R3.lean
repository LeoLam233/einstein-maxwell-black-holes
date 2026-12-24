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

theorem actual_stationary_square_continuous (H : ClassificationInput (M:=M) (S:=S)) :
    Continuous (fun x => H.g x (H.T x) (H.T x)) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  let e := extChartAt STModel p
  let z := e p
  let V := normWrittenFlowV (H.normWrittenOriginalFlow p)
  let X := fun x : SpaceTimeModel => chartB (coordTensor H.g p) x (V x) (V x)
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
  have hx : ContinuousAt X z := ((hAz.clm_apply hv).clm_apply hv).continuousAt
  have he : ContinuousAt e p :=
    (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  refine (hx.comp he).congr ?_
  filter_upwards [(isOpen_extChartAt_source p).eventually_mem hp] with q hq
  have hRead := H.norm_original_generator_is_same_T p (e.map_source hq)
  have hy := e.left_inv hq
  change X (e q) = H.g q (H.T q) (H.T q)
  have hvq : V (e q) = chartForward p q (H.T q) := by
    change V (e q) = chartForward p (e.symm (e q)) (H.T (e.symm (e q))) at hRead
    rwa [hy] at hRead
  unfold X
  rw [hvq,chartB_read_at_source H.g p q hq,chartBackward_forward p q hq]

theorem horizon_generator_physical_tube_barrier
    (H : ClassificationInput (M:=M) (S:=S))
    {E B : Type*} [NormedAddCommGroup E] [TopologicalSpace B] [CompactSpace B]
    (ψ : E × B → M) (ℓ : ℝ → M) (χ : ℝ) (hχ : 0 < χ)
    (hψ : Continuous ψ)
    (hCenter : ∀ b, 0 ≤ H.g (ψ (0,b)) (H.T (ψ (0,b))) (H.T (ψ (0,b))))
    (hLine : ∀ s, H.g (ℓ s) (H.T (ℓ s)) (H.T (ℓ s)) = -χ) :
    ∃ ε > 0, ∀ x : E, ‖x‖ < ε → ∀ b,
      -χ/2 < H.g (ψ (x,b)) (H.T (ψ (x,b))) (H.T (ψ (x,b))) ∧
      ∀ s, ψ (x,b) ≠ ℓ s :=
  H.horizon_generator_tube_disjoint_fixed_line ψ ℓ χ hχ
    (H.actual_stationary_square_continuous.comp hψ) hCenter hLine

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_stationary_square_continuous
#print axioms EMClassification.ClassificationInput.horizon_generator_physical_tube_barrier
