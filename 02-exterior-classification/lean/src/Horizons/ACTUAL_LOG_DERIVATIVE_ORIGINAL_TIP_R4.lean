import GEODESIC_ACTUAL_NORMAL_WORLD_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

/-- The real derivative of the original normal logarithm carries
the original outgoing normal tip back to the original launch
vector. Both are computed from the same geodesic endpoint map. -/
theorem log_derivative_original_tip
    (hG : RegularSpray G O) {x y : SpaceTimeModel}
    (hx : x ∈ ball z B.r) (hy : y ∈ ball z B.r) :
    fderiv ℝ (B.log x) y (B.tip x y) = B.log x y := by
  let v := B.log x y
  let F := A.endpoint x
  let L := B.log x
  have hv : v ∈ ball (0:SpaceTimeModel) B.δ := by
    rw [mem_ball,dist_zero_right]
    exact (B.velocity_small hx hy).trans (half_lt_self B.δ_pos)
  have hF : DifferentiableAt ℝ F v :=
    (A.exp_regular (B.log_domain hx hy)).differentiableAt (by norm_num)
  have hPair : DifferentiableAt ℝ (fun w : GeodesicState => B.log w.1 w.2) (x,y) :=
    (B.log_regular hx hy).differentiableAt (by norm_num)
  have hIn : DifferentiableAt ℝ (fun w : SpaceTimeModel => (x,w)) y :=
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).differentiableAt
  have hL : DifferentiableAt ℝ L y := hPair.comp y hIn
  have hFy : F v = y := B.endpoint_log hx hy
  have hL' : HasFDerivAt L (fderiv ℝ L y) (F v) := hFy.symm ▸ hL.hasFDerivAt
  have hD := hL'.comp v hF.hasFDerivAt
  have hEq : id =ᶠ[𝓝 v] L ∘ F := by
    filter_upwards [isOpen_ball.mem_nhds hv] with w hw
    change w = L (F w)
    exact (B.log_left hx (by simpa only [mem_ball,dist_zero_right] using hw)).symm
  have hComp := (hD.congr_of_eventuallyEq hEq).unique (hasFDerivAt_id v)
  have hVec := congrArg (fun J : SpaceTimeModel →L[ℝ] SpaceTimeModel => J v) hComp
  have hTip : B.tip x y = fderiv ℝ F v v := B.tip_eq hG hx hy
  simpa only [hTip,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hVec

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.log_derivative_original_tip
