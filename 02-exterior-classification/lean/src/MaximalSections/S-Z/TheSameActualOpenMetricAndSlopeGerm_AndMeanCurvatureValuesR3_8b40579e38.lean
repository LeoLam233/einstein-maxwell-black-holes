import C30RTod5TheActualNormalizedTwoPowerBarriersWithTheirTrueAffineClockGermsPayBothStrictSignsOfTheSameOriginalWrittenHeightsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- A true open re-read of the installed metric and of the
slope leaves the genuine divergence unchanged. In particular,
agreement only at the center is never used as a derivative. -/
theorem c30rTod5_the_same_open_metric_and_slope_have_the_identical_written_graph_pressure_and_actual_mean_curvature
    (G H:Cov2)(p q:GraphSlopeField)(z:SpaceTimeModel)
    (g:G=ᶠ[𝓝 z] H)(s:p=ᶠ[𝓝 z] q):
    stationaryGraphPressure G p z=stationaryGraphPressure H q z ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G p) z=
      chartVectorDivergence H (stationaryGraphNormalCoord H q) z:=by
  have E:stationaryGraphPressure G p=ᶠ[𝓝 z]stationaryGraphPressure H q:=by
    filter_upwards [g,s] with w hw sw
    simp only [stationaryGraphPressure,hw,sw]
  have R:stationaryGraphNormalCoord G p=ᶠ[𝓝 z]stationaryGraphNormalCoord H q:=by
    filter_upwards [g,s,E] with w ww qw pw
    simp only [stationaryGraphNormalCoord,ww,qw,pw]
  refine ⟨E.eq_of_nhds,?_⟩
  unfold chartVectorDivergence
  apply Finset.sum_congr rfl
  intro i _
  have d:(fun w=>stationaryGraphNormalCoord G p w i)=ᶠ[𝓝 z]
      (fun w=>stationaryGraphNormalCoord H q w i):=R.mono (fun w h=>congrArg (fun v:SpaceTimeModel=>v i) h)
  unfold chartPartial
  have C (j k l:Ix4):chartPartial (fun w=>G w j k) z l=chartPartial (fun w=>H w j k) z l:=by
    unfold chartPartial
    have A:(fun w=>G w j k)=ᶠ[𝓝 z](fun w=>H w j k):=
      g.mono (fun w hw=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A j k) hw)
    rw [A.fderiv_eq]
  have Γ (j k l:Ix4):christoffel G z j k l=christoffel H z j k l:=by
    unfold christoffel
    simp only [g.eq_of_nhds,C]
  rw [d.fderiv_eq,R.eq_of_nhds]
  simp only [Γ]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_open_metric_and_slope_have_the_identical_written_graph_pressure_and_actual_mean_curvature
