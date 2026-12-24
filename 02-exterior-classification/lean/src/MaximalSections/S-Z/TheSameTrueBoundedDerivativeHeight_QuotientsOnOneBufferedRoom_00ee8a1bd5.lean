import TOD4_GRAPH_ACTUAL_OUTER_SLOPE_HOLDER_JET_COMPOSITION_R2
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- A global Lipschitz auxiliary is needed only by the existing
Euclidean difference quotient theorem. On the true buffered
ball it is identically the same original height, with precisely
the same smooth germ, derivative and prescribed graph. -/
theorem c30rTod5_the_same_true_height_has_a_global_lipschitz_auxiliary_with_its_identical_smooth_germ_on_the_buffer
    (u:V→ℝ)(z:V)(r R:ℝ)(rR:r<R)(L:NNReal)
    (uS:ContDiffOn ℝ ∞ u (ball z R))
    (der:∀x∈closedBall z r,‖fderiv ℝ u x‖≤(L:ℝ)):
    ∃w:V→ℝ,LipschitzWith L w ∧ EqOn u w (closedBall z r) ∧
      ContDiffOn ℝ ∞ w (ball z r) ∧ ∀x∈ball z r,fderiv ℝ w x=fderiv ℝ u x:=by
  have U:closedBall z r⊆ball z R:=closedBall_subset_ball rR
  have ud(x:V)(X:x∈closedBall z r):DifferentiableAt ℝ u x:=
    (uS.contDiffAt (isOpen_ball.mem_nhds (U X))).differentiableAt (by simp)
  have Lp:LipschitzOnWith L u (closedBall z r):=by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x X y Y
    simpa only [dist_eq_norm] using
      (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le ud der Y X
  obtain ⟨w,wl,wr⟩:=Lp.extend_real
  refine ⟨w,wl,wr,?_ ,?_⟩
  · exact (uS.mono (ball_subset_ball rR.le)).congr (fun x X=>(wr (ball_subset_closedBall X)).symm)
  · intro x X
    have eq:u=ᶠ[𝓝 x]w:=(isOpen_ball.eventually_mem X).mono (fun y Y=>wr (ball_subset_closedBall Y))
    exact eq.fderiv_eq.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_height_has_a_global_lipschitz_auxiliary_with_its_identical_smooth_germ_on_the_buffer
