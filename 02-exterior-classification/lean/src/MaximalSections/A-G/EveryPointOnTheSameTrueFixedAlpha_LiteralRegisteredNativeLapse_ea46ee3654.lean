import C30RTod5TheSameActualNormalizedExtremeCompactRootPaysItsOwnGeometricAndNativeComparisonDataOnTheTrueFixedAlphaRoomR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
    [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- No separate maximal surface or observer is chosen on the receiving
ball. At every point where its actual graph is in the physical room, the
retained canonical filling gives all geometric and original lapse fields
for the same written height. -/
theorem c30rTod5_one_actual_normalized_extreme_zero_pays_every_point_of_its_induced_fixed_alpha_roof_and_exact_same_native_base_lapse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) D)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)
    (base:D)(u:D→ᵇℝ)(root:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L v) (L w))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (X:E→M)(time:E→ℝ)(q:E→C30RBase H)(r:V→C30RBase H)
    (T:E→E)(O:Opens E)(U:Opens V)(w:V→ℝ)(ws:ContDiffOn ℝ ∞ w U):
    letI:=H.actualOrbitChartedSpace
    let Y:=fun z:E=>(N.product (time z,q z)).val
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
    let j:=actualGraphTiltedRepackImmersion w
    let W:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord K W∘j
    let b:=fun x:V=>P (q (j x))
    let price:=fun x:V=>actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (b x) (u∘(A.chart (b x)).symm)
    let L:=fun x:V=>c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (b x))
    let Nb:=fun x:V=>(L x)^(1/3:ℝ)/Real.sqrt (price x)
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀z∈O,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z)→
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)→
    (∀z∈O,IsUnit (G z).det ∧ (G z).transpose=G z)→
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z))→
    (∀y∈U,j y∈O→X (j y)=(N.product (u (P (r y)),r y)).val)→
    (∀z∈O,(∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w))∧G z 0 0<0)→
    ∀x∈U,j x∈O→
      (0<stationaryGraphPressure K W (j x) ∧ chartB K (j x) (n x) (n x)= -1 ∧
        (∀v,chartB K (j x) (n x) (fderiv ℝ j x v)=0) ∧
        actualGraphImmersionMaximalGauge K j n x=0 ∧ chartB K (j x) (n x) (eAxis 0)<0) ∧
      0<price x ∧ |Nb x|=(c30rGlobalL Qe s (Y (j x)))^(1/3:ℝ)*
        |chartB K (j x) (n x) (T (j x))|:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro Y G K j W n b price L Nb reg ambient gs gd kt graph lor₀ x xu xo
  have smooth:ContDiffAt ℝ ∞ w x:=ws.contDiffAt (U.isOpen.mem_nhds xu)
  have eval:=c30rTod5_the_same_actual_true_normalized_sharp_zero_pays_its_own_fixed_alpha_geometry_and_original_native_comparison_lapse
    N Qe A F P s ss base u root inv lor gap X time q r T O U w x xu smooth
    reg ambient gs gd kt xo graph (lor₀ (j x) xo).1 (lor₀ (j x) xo).2
  exact eval.2.2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_normalized_extreme_zero_pays_every_point_of_its_induced_fixed_alpha_roof_and_exact_same_native_base_lapse
