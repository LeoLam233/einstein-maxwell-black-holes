import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_CHART_UNIT_NORMAL_DIVERGENCE_IS_THE_ORIGINAL_IMMERSION_MAXIMAL_GAUGE_R5
import integration_tod3.RestActualTrueHarmonicSlice
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel
theorem kn_actual_the_genuine_section_maximal_gauge_is_exactly_the_canonical_ambient_metric_Hessian_trace_in_every_real_physical_chart_and_uses_only_the_original_normal_at_its_point
    (g:Cov2) (j N:SpaceModel→E) (x:SpaceModel) (C:MetricConnectionAt g (j x)) (js:ContDiffAt ℝ 2 j x):
    let ds:=fun i:Ix3=>fderiv ℝ j x (endUnitAxis i)
    let h:SpinRealMatrix:=fun i k=>chartB g (j x) (ds i) (ds k)
    let B:SpinRealMatrix:=fun i k=> -chartB g (j x) (N x)
      (chartGamma g (j x) (ds i) (ds k)+fderiv ℝ (fun w=>fderiv ℝ j w (endUnitAxis k)) x (endUnitAxis i))
    actualGraphImmersionNativeH g j x=h ∧ actualGraphImmersionNativeK g j N x=B ∧
      actualGraphImmersionMaximalGauge g j N x=Matrix.trace (h⁻¹*B):=by
  intro ds h B
  have dd:DifferentiableAt ℝ (fderiv ℝ j) x:=(js.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have K:actualGraphImmersionNativeK g j N x=B:=by
    ext i k
    let ev:(SpaceModel→L[ℝ]E)→L[ℝ]E:=ContinuousLinearMap.apply ℝ E (endUnitAxis k)
    have eq:fderiv ℝ (fun w=>fderiv ℝ j w (endUnitAxis k)) x=ev.comp (fderiv ℝ (fderiv ℝ j) x):=(ev.hasFDerivAt.comp x dd.hasFDerivAt).fderiv
    change -chartB g (j x) (N x) (immersionSecond g j x (endUnitAxis i) (endUnitAxis k))=_
    rw [immersionSecond_apply]
    change -chartB g (j x) (N x) (_+_)= -chartB g (j x) (N x) (_+fderiv ℝ (fun w=>fderiv ℝ j w (endUnitAxis k)) x (endUnitAxis i))
    rw [eq,ContinuousLinearMap.comp_apply]
    exact congrArg (fun w:E=> -chartB g (j x) (N x) w)
      (add_comm (fderiv ℝ (fderiv ℝ j) x (endUnitAxis i) (endUnitAxis k))
        (chartGamma g (j x) (fderiv ℝ j x (endUnitAxis i)) (fderiv ℝ j x (endUnitAxis k))))
  have H:actualGraphImmersionNativeH g j x=h:=rfl
  exact ⟨H,K,by rw [actualGraph_same_maximal_gauge_is_induced_shape_trace g j N x C js,H,K]⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_section_maximal_gauge_is_exactly_the_canonical_ambient_metric_Hessian_trace_in_every_real_physical_chart_and_uses_only_the_original_normal_at_its_point
