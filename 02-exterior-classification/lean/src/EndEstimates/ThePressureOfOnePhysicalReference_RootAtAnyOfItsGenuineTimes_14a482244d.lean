import C30RTod6TheActualRimBoundsAndSinglePhysicalReferenceOnOneEnlargedOriginalCompactGiveEveryMovingGraphItsUniformAngleWhileTheFillingManifoldsChange
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- The original comparison-clock pressure is a scalar of the *same*
regular graph germ. A lower bound measured in some covering tile at the
height of the actual root pays the same bound at the centered chart of
that point and every other true time, with no comparability constant. -/
theorem c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
    {X B:Type*}[TopologicalSpace X][TopologicalSpace B]
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)(s:ℝ)
    (P:OpenPartialHomeomorph X B)(E:OpenPartialHomeomorph X SpaceModel)
    (V:Set X)(Vo:IsOpen V)(VP:V⊆P.source)(q:X)(qV:q∈V)(qE:q∈E.source)
    (k:B)(G:Cov2)(w:X→ℝ)(pad:B→ℝ)
    (wc:∀p,ContDiffOn ℝ 2 (pad∘(A.chart p).symm) (A.chart p).target)
    (near:pad=ᶠ[𝓝 (P q)]w∘P.symm)
    (same:C30RTod6OneTrueUnchangedChartOfThisMovingFilling A F s P V E k G)
    (t c:ℝ):
    graphActualClockSquare G (c30rTod5TrueComparisonClock (w∘E.symm) c) (actualAxisRepack.symm (t,E q))=
      actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P q) (pad∘(A.chart (P q)).symm):=by
  let J:=A.chart k
  let G':=(F.nativeSharp s).metricAt 0 k
  let z:=actualAxisRepack.symm (t,E q)
  let θ:=c30rTod5TrueComparisonClock (w∘E.symm) c
  let θ':=c30rTod5TrueComparisonClock (pad∘J.symm) c
  have orig:=same q qV qE
  have yJ:J.symm (E q)=P q:=(congrArg J.symm orig.2.1.symm).trans (J.left_inv orig.1)
  have tJ:E q∈J.target:=orig.2.1 ▸ J.map_source orig.1
  obtain ⟨W,wo,yw,_,_,wb,_⟩:=c30rTod2_the_actual_positive_page_and_its_padded_comparison_clock_keep_one_literal_written_reserve_at_every_true_height
     P E J V Vo VP q qV qE G G' w pad c near same
  let O:Set SpaceTimeModel:=(fun x:SpaceTimeModel=>(actualAxisRepack x).2) ⁻¹' W
  have oo:IsOpen O:=wo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have zo:z∈O:=by
    change (actualAxisRepack (actualAxisRepack.symm (t,E q))).2∈W
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using yw
  have cl:θ'=ᶠ[𝓝 z]θ:=by
    filter_upwards [oo.mem_nhds zo] with x hx
    change axisRead 0 x-(pad∘J.symm) (actualAxisRepack x).2+c=axisRead 0 x-(w∘E.symm) (actualAxisRepack x).2+c
    rw [wb hx]
  have mat:G' z=G z:=orig.2.2 t
  have cov:graphActualClockCovector θ' z=graphActualClockCovector θ z:=by
    funext i
    change fderiv ℝ θ' z (eAxis i)=fderiv ℝ θ z (eAxis i)
    rw [cl.fderiv_eq]
  have equal:graphActualClockSquare G' θ' z=graphActualClockSquare G θ z:=by
    simp only [graphActualClockSquare,graphActualClockGradient,mat,cov]
  have center:=c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A (F.nativeSharp s) 0 pad wc k (E q) tJ c t
  rw [yJ] at center
  exact equal.symm.trans center
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
