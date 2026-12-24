import GEODESIC_ACTUAL_NORMAL_WORLD_R4
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_C1_uniform_on_compact_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (K : Set E) (hK : IsCompact K) (hC : Convex ℝ K)
    (h : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ N : NNReal, LipschitzOnWith N f K := by
  have hD : ContinuousOn (fderiv ℝ f) K := fun x hx =>
    ((h x hx).fderiv_right_succ (n := 0)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hD.norm).bddAbove
  let N := Real.toNNReal M
  refine ⟨N,hC.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x hx => ((h x hx).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt) ?_⟩
  intro x hx
  change ‖fderiv ℝ f x‖ ≤ (N : ℝ)
  exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

theorem world_terminal_contDiffAt {x y : SpaceTimeModel}
    (hx : x ∈ ball z B.r) (hy : y ∈ ball z B.r) :
    ContDiffAt ℝ 1 (B.world x) y := by
  let L := B.log x
  have hP : ContDiffAt ℝ (1+1) (fun q : SpaceTimeModel => (x,q)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hL : ContDiffAt ℝ 1 L y := ((B.log_regular hx hy).comp y hP).of_le (by decide)
  exact ((chartB G x).contDiff.contDiffAt.comp y hL).clm_apply hL

theorem world_terminal_lipschitz_closed_ball {x : SpaceTimeModel}
    (hx : x ∈ ball z B.r) {r : ℝ} (hr : r < B.r) :
    ∃ N : NNReal, LipschitzOnWith N (B.world x) (closedBall z r) :=
  horizon_C1_uniform_on_compact_convex _ _ (isCompact_closedBall _ _)
    (convex_closedBall _ _) (fun _ hy =>
      B.world_terminal_contDiffAt hx (closedBall_subset_ball hr hy))

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.horizon_C1_uniform_on_compact_convex
#print axioms EMClassification.ActualNormalBox.world_terminal_contDiffAt
#print axioms EMClassification.ActualNormalBox.world_terminal_lipschitz_closed_ball
