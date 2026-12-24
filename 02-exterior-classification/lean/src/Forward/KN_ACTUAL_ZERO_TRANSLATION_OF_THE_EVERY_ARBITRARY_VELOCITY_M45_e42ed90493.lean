import integration_tod3.PairedFluxActualKillingLapseDerivative
import integration_tod3.StationaryActualChartTimeJets

/-! Translation invariance of every true native coefficient implies the
Killing equation as a tensor, not only as a selected frame identity. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryRicci SwitchedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_time_axis_of_a_genuinely_stationary_original_box_satisfies_the_Killing_equation_for_all_tangent_vectors
    (G:Cov2) (Ω:Set E) (O:IsOpen Ω) (y:E) (hy:y∈Ω) (c:MetricConnectionAt G y)
    (st:∀i j,translationInvariantOn (eAxis 0) (fun a=>G a i j) Ω) (v w:E):
    chartB G y (normChartNabla G (fun _=>eAxis 0) y v) w+
      chartB G y v (normChartNabla G (fun _=>eAxis 0) y w)=0 := by
  let T:=eAxis 0
  have m:∀ᶠ r:ℝ in 𝓝 0,y+r • T∈Ω:=by
    have cc:ContinuousAt (fun r:ℝ=>y+r • T) 0:=(continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have L:Tendsto (fun r:ℝ=>y+r • T) (𝓝 0) (𝓝 y):=by simpa only [zero_smul,add_zero] using cc.tendsto
    exact L.eventually (O.eventually_mem hy)
  have eq:(chartB G∘normChartLine y T)=ᶠ[𝓝 (0:ℝ)](fun _=>chartB G y):=by
    filter_upwards [m] with r hr
    have a:G (y+r • T)=G y:=Matrix.ext (fun i j=>st i j r y hy hr)
    change chartB G (y+r • T)=chartB G y
    unfold chartB
    rw [a]
  have d:=norm_chart_line_differentiates (chartB G) T (c.B.differentiableAt (by decide))
  have d0:fderiv ℝ (chartB G) y T=0:=d.unique ((hasDerivAt_const (𝕜:=ℝ) 0 (chartB G y)).congr_of_eventuallyEq eq)
  have comp:=c.compat.self_of_nhds T v w
  rw [d0] at comp
  have j (k:E):normChartNabla G (fun _=>eAxis 0) y k=chartGamma G y T k:=by
    unfold normChartNabla
    rw [(hasFDerivAt_const (𝕜:=ℝ) (eAxis 0) y).fderiv,zero_apply,zero_add]
    exact c.torsion k T
  rw [j,j]
  exact comp.symm

theorem kn_actual_original_metric_compatibility_differentiates_any_true_pair_of_spacetime_vector_fields
    (G:Cov2) (y:E) (c:MetricConnectionAt G y) (U V:E→E) (Ud:DifferentiableAt ℝ U y) (Vd:DifferentiableAt ℝ V y) (w:E):
    fderiv ℝ (fun z=>chartB G z (U z) (V z)) y w=
      chartB G y (normChartNabla G U y w) (V y)+chartB G y (U y) (normChartNabla G V y w) := by
  let r:=normChartLine y w
  have r0:r 0=y:=by simp [r,normChartLine]
  have hh:=c.pair_deriv (normChartLine_jet y w) r0 (norm_chart_line_differentiates U w Ud) (norm_chart_line_differentiates V w Vd)
  have rhs:HasDerivAt ((fun z=>chartB G z (U z) (V z))∘r)
      (chartB G y (normChartNabla G U y w) (V y)+chartB G y (U y) (normChartNabla G V y w)) 0:=by
    change HasDerivAt (fun t=>chartB G (normChartLine y w t) (U (normChartLine y w t)) (V (normChartLine y w t))) _ 0
    change normChartLine y w 0=y at r0
    simpa only [Function.comp_apply,r0,normChartNabla] using hh
  have hd:DifferentiableAt ℝ (fun z=>chartB G z (U z) (V z)) y:=
    ((c.B.differentiableAt (by decide)).clm_apply Ud).clm_apply Vd
  exact (norm_chart_line_differentiates _ w hd).unique rhs

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_time_axis_of_a_genuinely_stationary_original_box_satisfies_the_Killing_equation_for_all_tangent_vectors
