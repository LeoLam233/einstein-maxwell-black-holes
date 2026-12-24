import TOD6_HORIZON_ACTUAL_FULL_HESSIAN_COMP_CHAIN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Same two true height Hessians are the Hessian of their difference
on the actual common open side. The equality uses the same
Fréchet derivatives and holds before taking the operator norm. -/
theorem horizon_true_wedge_difference_hessian_same_height_fields
    (p q : E → F) (U : Set E) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hp : ContDiffOn ℝ (1+1) p U) (hq : ContDiffOn ℝ (1+1) q U) :
    fderiv ℝ (fderiv ℝ (p-q)) x =
      fderiv ℝ (fderiv ℝ p) x - fderiv ℝ (fderiv ℝ q) x := by
  have hNear : (fderiv ℝ (p-q)) =ᶠ[𝓝 x] (fun y => fderiv ℝ p y - fderiv ℝ q y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have Hp := (hp y hy).contDiffAt (hU.mem_nhds hy)
    have Hq := (hq y hy).contDiffAt (hU.mem_nhds hy)
    exact ((Hp.differentiableAt (by decide)).hasFDerivAt.sub
      (Hq.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hp₂ := ((hp x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right_succ.differentiableAt (by decide)
  have hq₂ := ((hq x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right_succ.differentiableAt (by decide)
  exact hNear.fderiv_eq.trans (hp₂.hasFDerivAt.sub hq₂.hasFDerivAt).fderiv

end
end EMClassification
#print axioms EMClassification.horizon_true_wedge_difference_hessian_same_height_fields
