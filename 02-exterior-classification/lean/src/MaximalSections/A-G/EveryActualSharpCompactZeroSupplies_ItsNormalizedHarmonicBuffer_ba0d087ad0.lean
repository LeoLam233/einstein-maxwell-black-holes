import C30RTod5TheActualRetainedSharpFillingGraphRewritesItsOwnHeightInTheTrueNormalizedHarmonicCartesianRoomR2
import C30RTod5TheSameGeometricMaximalHeightInTheActuallyStationaryHarmonicRoomPaysItsOwnClassicalCartesianFluxR2
import C30RTod6AnActualRecedingCompactResidualSuppliesItsEntireGeometricMaximalEquationAndCanonicalFutureNormalDirectlyAfterTheGenuineLocalTimeMixingAndUnitChange

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford C30RSeatEnds
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- The normalized Cartesian roof of the same actual positive compact
zero now pays its own smooth geometric normal and exact zero mean-curvature
gauge. No boundary slope, guessed normal, or second regraph is supplied. -/
theorem c30rTod5_the_actual_native_sharp_zero_supplies_its_same_stationary_maximal_equation_on_the_true_normalized_harmonic_cartesian_buffer
    {M S D:Type*}[TopologicalSpace M][TopologicalSpace S][TopologicalSpace D][T2Space D]
    [ChartedSpace E M][ChartedSpace V S][ChartedSpace V D]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][IsManifold CutModel ∞ D]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(T:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) D)(k:OpenPartialHomeomorph (C30RBase H) V)
    (u:D→ᵇℝ)(s:ℝ)(q:V)(ε ν ℓ:ℝ)(εp:0<ε)(νp:0<ν)(ℓp:0<ℓ)
    (U:Set V)(Uo:IsOpen U)(W:Opens E)
    (uc:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (pressure:(T.nativeSharp s).pressureAdmissible 0 u)
    (zero:actualFillingCompactADMPhysicalResidual A (T.nativeSharp s) 0 u=0):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let X:=fun y:V=>q+ε • y
    let h:=fun y:V=>u (P (k.symm (X y)))/(ε*ν)
    let J:=actualGraphTiltedRepackImmersion h
    let B:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let K:=fun y:V=>restMassActualNativeSpacetimeTensorPull B (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let a₁:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
    let B₁:=fun (y:V) (i j:Ix4)=>a₁ i*a₁ j*K (X y) i j
    let G:Cov2:=fun z=>B₁ (actualAxisRepack z).2
    let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘J
    (∀x∈U,X x∈k.target ∧ k.symm (X x)∈P.source)→
    (∀p∈P.source,∀r∈P.source,r∈(extChartAt CutModel p).source→
       let a:=A.chart (P p)
       let e:=extChartAt CutModel p
       P r∈a.source ∧ a (P r)=e r ∧ ∀t:ℝ,
       (T.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e r))=
         c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e r)))→
    ContMDiffOn CutModel CutModel ∞ k k.source →
    ContMDiffOn CutModel CutModel ∞ k.symm k.target →
    (∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
       chartB ((T.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))→
    MapsTo J U W→
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
    (∀z∈W,(G z).det<0)→(∀z∈W,(G z).transpose=G z)→
    (∀z∈W,∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w))→
    (∀z∈W,chartB G z (eAxis 0) (eAxis 0)<0)→
    ContDiffOn ℝ ∞ h U ∧
    ∀x∈U,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (J x) ∧
      (∑i:Ix3,graphDir (endUnitAxis i)
        (fun y=>c30rTod5OldHarmonicCartesianFlux B₁ i (y,actualGraphSpatialLiftSlope h y)) x)=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro X h J B K a₁ B₁ G n owns kept ks ki oldLor jW gs gd gy lor time
  have regraph (x:V)(hx:x∈U):=
    c30rTod5_the_same_actual_retained_native_graph_has_its_own_exact_smooth_cartesian_regraph_in_the_same_normalized_units
      N Qe A T P k u s q ε ν ℓ εp νp x (owns x hx).1 (owns x hx).2
      (kept _ (owns x hx).2) ks ki (uc _)
  have hs:ContDiffOn ℝ ∞ h U:=by
    intro x hx
    obtain ⟨_,_,_,_,_,hs,_,_⟩:=regraph x hx
    exact hs.contDiffWithinAt
  have geom(x:V)(hx:x∈U):
      0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (J x) ∧
      chartB G (J x) (n x) (n x)= -1 ∧ chartB G (J x) (n x) (eAxis 0)<0 ∧
      (∀v,chartB G (J x) (n x) (fderiv ℝ J x v)=0) ∧ actualGraphImmersionMaximalGauge G J n x=0:=by
    obtain ⟨O,F,Osub,hit,RS,hs₀,iso,germ⟩:=regraph x hx
    let p:=k.symm (X x)
    let R:=fun y:V=>(extChartAt CutModel p) (k.symm (X y))
    exact c30rTod6_the_genuine_compact_ADM_residual_supplies_its_regular_future_normal_and_zero_geometric_trace_after_its_actual_local_time_mixing_reread_in_any_positive_metric_units
      A (T.nativeSharp s) 0 (P p) u uc pressure zero O Osub (fun y hy=>oldLor _ y (Osub hy)) G W gs (fun z Z=>(gd z Z).ne) gy F R h (ℓ/ε) (div_pos ℓp εp) x
      (RS.of_le (by simp)) (hs₀.differentiableAt (by simp)) hit (jW hx) iso germ (lor _ (jW hx)) (time _ (jW hx))
  let OU:Opens V:=⟨U,Uo⟩
  have law:=
    (c30rTod5_the_actual_geometric_stationary_harmonic_height_satisfies_its_original_classical_cartesian_flux_law B₁ h OU W
        gs gd gy lor hs jW (fun x X=>let z:=geom x X;⟨z.1,z.2.2.2.1,z.2.2.2.2⟩)).2
  exact ⟨hs,fun x X=>⟨(geom x X).1,law x X⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_sharp_zero_supplies_its_same_stationary_maximal_equation_on_the_true_normalized_harmonic_cartesian_buffer
