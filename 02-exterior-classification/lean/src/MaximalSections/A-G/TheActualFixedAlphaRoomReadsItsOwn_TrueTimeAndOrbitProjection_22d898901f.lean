import C30RTod5TheSameActualRetainedNativeRootReadsItsComparisonLapseFromItsTimeMixedExtremeFixedAlphaGraphWithoutANewObserverR2
import C30RTod5TheSameExtremeAmbientProductKeepsItsActualPhysicalPullAndEveryLocalJetBeforeTheNativeMaximalityReadR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S B:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace B][T2Space B][ChartedSpace V B][IsManifold CutModel ∞ B]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The native comparison lapse of a retained compact solution is read at the
same physical event as its fixed-alpha recut. The exact original projection
and clock produce the graph germ automatically, so neither the direction nor
the convergence of a second normal need be assumed. -/
theorem c30rTod5_the_actual_native_comparison_lapse_is_the_fixed_alpha_normal_pairing_of_its_own_regular_time_and_orbit_read
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) B)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(u:B→ℝ)
    (uc:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (ad:(F.nativeSharp s).pressureAdmissible 0 u)
    (gap:∀m∈H.outside,c30rOriginalF H m<1)
    (O:Opens E)(time:E→ℝ)(q:E→C30RBase H)(T:E→E)
    (w:V→ℝ)(x:V)(ws:ContDiffAt ℝ ∞ w x):
    letI:=H.actualOrbitChartedSpace
    let Y:=fun z:E=>(N.product (time z,q z)).val
    let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
    let k:=actualGraphTiltedRepackImmersion w
    let z:=k x
    let p:=q z
    let b:=P p
    let h:=u∘(A.chart b).symm
    let price:=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b h
    let L:=c30rTod2OriginalStationaryComparisonL N Qe s (P.symm b)
    let n:=stationaryGraphNormalCoord K (actualGraphVerticalPhysicalSlope w) z
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀z∈O,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z)→
    z∈O→(∀ᶠ y in 𝓝 x,time (k y)=u (P (q (k y))))→
    (K z).transpose=K z→IsUnit (K z).det→
    (∃L:E≃L[ℝ]E,∀v w,chartB K z v w=graphMinkowskiPair (L v) (L w))→
    0<stationaryGraphPressure K (actualGraphVerticalPhysicalSlope w) z→
    mfderiv NativeSpaceTimeModel STModel Y z (T z)=H.T (Y z)→
    0<price ∧ L^(1/3:ℝ)/Real.sqrt price=(c30rGlobalL Qe s (Y z))^(1/3:ℝ)*|chartB K z n (T z)|:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro Y K k z p b h price L n reg data Z root sym det lor Ppos kt
  let a:=extChartAt CutModel p
  let c:=A.chart b
  let R:V→V:=fun y=>a (q (k y))
  have pp:p∈P.source:=(data z Z).1
  have pa:p∈a.source:=mem_extChartAt_source p
  have known:=reg p p pp pp pa
  have ch:c b=a p:=known.2.1
  have ks:ContDiffAt ℝ ∞ k x:=actualAxisRepack.symm.contDiff.contDiffAt.comp x (ws.prodMk contDiffAt_id)
  have ro:ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z:=(data z Z).2.2
  have qk:ContMDiffAt CutModel CutModel ∞ (q∘k) x:=ro.comp x (contMDiffAt_iff_contDiffAt.mpr ks)
  have spa:ContMDiffAt CutModel CutModel ∞ a p:=contMDiffAt_extChartAt' (by simpa only [a,extChartAt_source] using pa)
  have rs:ContDiffAt ℝ ∞ R x:=contMDiffAt_iff_contDiffAt.mp (spa.comp x qk)
  have ts:ContMDiffAt NativeSpaceTimeModel RModel ∞ time z:=contMDiffAt_iff_contDiffAt.mpr (data z Z).2.1
  have Yd:MDifferentiableAt NativeSpaceTimeModel STModel Y z:=by
    have val:ContMDiffAt STModel STModel ∞ (fun y:H.actualOutsideOpen=>y.val) (N.product (time z,q z)):=
      (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt
    exact (val.comp z (N.productSmooth.contMDiffAt.comp z (ts.prodMk ro))).mdifferentiableAt (by simp)
  have sameR:R x=c b:=ch.symm
  have openR:∀ᶠ y in 𝓝 x,k y∈O:=ks.continuousAt (O.isOpen.mem_nhds Z)
  have near:∀ᶠ y in 𝓝 x,q (k y)∈a.source:=qk.continuousAt (isOpen_extChartAt_source p |>.mem_nhds pa)
  have read: (Y∘k)=ᶠ[𝓝 x](c30rSourceRoom N p)∘(actualGraphTiltedRepackImmersion h∘R):=by
    filter_upwards [openR,near,root] with y yh ya ht
    have w₀:=reg p (q (k y)) pp (data _ yh).1 ya
    have hp:h (R y)=u (P (q (k y))):=by
      change u (c.symm (R y))=_
      have r:c (P (q (k y)))=R y:=w₀.2.1
      rw [←r,c.left_inv w₀.1]
    change (N.product (time (k y),q (k y))).val=
        (N.product (h (R y),a.symm (R y))).val
    rw [hp,ht]
    change (N.product (u (P (q (k y))),q (k y))).val=
        (N.product (u (P (q (k y))),a.symm (a (q (k y))))).val
    rw [a.left_inv ya]
  have exactG:(F.nativeSharp s).metricAt 0 b (actualGraphTiltedRepackImmersion h (c b))=
      c30rGSharpFromOriginal N Qe p s (actualGraphTiltedRepackImmersion h (c b)):=by
    simpa only [actualGraphTiltedRepackImmersion,ch,c] using known.2.2 (h (c b))
  exact c30rTod5_the_native_comparison_lapse_of_the_same_actual_sharp_root_is_exactly_the_base_scale_times_its_true_fixed_alpha_graph_pairing
    N Qe A F P p pp s ss u ad ((uc b).of_le (by simp)) gap Y w x
    (ws.differentiableAt (by simp)) R (rs.differentiableAt (by simp)) (T z)
    ch exactG sameR read Yd sym det lor Ppos kt
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_comparison_lapse_is_the_fixed_alpha_normal_pairing_of_its_own_regular_time_and_orbit_read
