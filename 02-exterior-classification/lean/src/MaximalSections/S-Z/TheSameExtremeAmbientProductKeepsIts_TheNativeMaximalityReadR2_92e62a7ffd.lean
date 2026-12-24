import C30RTod5TheAlreadySelectedExtremeAngularReaderPaysItsActualFixedAlphaLorentzAndCompleteMetricBudgetForAllCanonicalParametersBeforeAnyCompactFilling
import C30RTod6TheActualPositiveNativeZeroOwnsItsEntireGeometricMaximalEquationInTheMovingFinitePhysicalRoomWithoutAPostulatedLocalCoordinateIsometryOrRegraph

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric ContinuousLinearMap C30RSeatEnds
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

/-- The exact original stationary product event on an open physical room
preserves all derivatives of its literal pulled metric, not merely its
pointwise value on the maximal graph. The original Killing column keeps the
same physical pushforward on the same room. -/
theorem c30rTod5_the_genuine_extreme_event_reread_keeps_the_same_four_metric_all_local_jets_and_the_physical_Killing_column
    (g:MetricField M)(X Y:E→M)(O:Opens E)(read:EqOn X Y O)(T:E→E):
    let G:=restMassActualNativeSpacetimeTensorPull X g
    let K:=restMassActualNativeSpacetimeTensorPull Y g
    EqOn G K O ∧
    (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) O→ContDiffOn ℝ ∞ (fun z=>K z i j) O) ∧
    (∀i j:Ix4,∀n:ℕ,∀z∈O,iteratedFDeriv ℝ n (fun x=>G x i j) z=
          iteratedFDeriv ℝ n (fun x=>K x i j) z) ∧
    ∀z∈O, mfderiv NativeSpaceTimeModel STModel X z (T z)=
      mfderiv NativeSpaceTimeModel STModel Y z (T z):=by
  intro G K
  have germ(z:E)(hz:z∈O):X=ᶠ[𝓝 z]Y:=(O.isOpen.eventually_mem hz).mono (fun w hw=>read hw)
  have d(z:E)(hz:z∈O):mfderiv NativeSpaceTimeModel STModel X z=
      mfderiv NativeSpaceTimeModel STModel Y z:=(germ z hz).mfderiv_eq
  have eq:EqOn G K O:=by
    intro z hz
    ext i j
    change g (X z) (mfderiv NativeSpaceTimeModel STModel X z (eAxis i))
        (mfderiv NativeSpaceTimeModel STModel X z (eAxis j))=
      g (Y z) (mfderiv NativeSpaceTimeModel STModel Y z (eAxis i))
        (mfderiv NativeSpaceTimeModel STModel Y z (eAxis j))
    rw [d z hz,read hz]
  refine ⟨eq,?_,?_,?_⟩
  · intro i j h
    exact h.congr (fun z hz=>(congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (eq hz)).symm)
  · intro i j n z hz
    have e:(fun x=>G x i j)=ᶠ[𝓝 z](fun x=>K x i j):=
      (O.isOpen.eventually_mem hz).mono (fun y hy=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (eq hy))
    exact (e.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds
  · intro z hz
    exact congrArg (fun L=>L (T z)) (d z hz)

set_option maxHeartbeats 0 in
/-- Express the native compact solution on its actual fixed-alpha room.
We use the real product writer for the analytic metric, whose same physical
jet is already proved above, so no extra covariance of the graph gauge
is needed and no arbitrary off-room extension affects the calculation. -/
theorem c30rTod5_the_same_retained_native_compact_zero_pays_its_regular_fixed_alpha_geometric_law_in_the_literal_original_product_receiving_room
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) B)(s:ℝ)(u:B→ᵇℝ)
    (uc:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (ad:(F.nativeSharp s).pressureAdmissible 0 u)
    (zero:actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
    (Lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
    (X:E→M)(O:Opens E)(time:E→ℝ)(q:E→C30RBase H)(T:E→E)(w:V→ℝ)(x:V)(ws:ContDiffAt ℝ ∞ w x):
    letI:=H.actualOrbitChartedSpace
    let Y:=fun z:E=>(N.product (time z,q z)).val
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
    let k:=actualGraphTiltedRepackImmersion w
    let Qw:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord K Qw∘k
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀z∈O,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z)→
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)→
    (∀z∈O,IsUnit (G z).det ∧ (G z).transpose=G z)→
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z))→
    k x∈O→(∀ᶠ y in 𝓝 x,time (k y)=u (P (q (k y))))→
    (∃L:E≃L[ℝ]E,∀v w,chartB G (k x) v w=graphMinkowskiPair (L v) (L w))→
    G (k x) 0 0<0→
    EqOn G K O ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>K z i j) O) ∧
    (∀i j n z,z∈O→ iteratedFDeriv ℝ n (fun a=>K a i j) z=iteratedFDeriv ℝ n (fun a=>G a i j) z) ∧
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel Y z (T z)=H.T (Y z)) ∧
    0<stationaryGraphPressure K Qw (k x) ∧ chartB K (k x) (n x) (n x)= -1 ∧
    (∀v,chartB K (k x) (n x) (fderiv ℝ k x v)=0) ∧
    actualGraphImmersionMaximalGauge K k n x=0 ∧ chartB K (k x) (n x) (eAxis 0)<0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro Y G K k Qw n reg data gs det killed inside root lor tm
  obtain ⟨eq,cs,jet,der⟩:=
    c30rTod5_the_genuine_extreme_event_reread_keeps_the_same_four_metric_all_local_jets_and_the_physical_Killing_column
      (c30rGlobalSharpTensor Qe s) X Y O (fun z hz=>(data z hz).2.2.2) T
  have eqGK:EqOn G K O:=eq
  have price(z:E)(hz:z∈O):IsUnit (K z).det ∧ (K z).transpose=K z:=by
    rw [←eqGK hz]
    exact det z hz
  have t₂(z:E)(hz:z∈O):mfderiv NativeSpaceTimeModel STModel Y z (T z)=H.T (Y z):=by
    rw [←der z hz,←(data z hz).2.2.2]
    exact killed z hz
  have yes:∃L:E≃L[ℝ]E,∀v w,chartB K (k x) v w=graphMinkowskiPair (L v) (L w):=by
    obtain ⟨L,hL⟩:=lor
    exact ⟨L,fun v w=>by
      have read:chartB K (k x) v w=chartB G (k x) v w:=by simp only [chartB_eval,←eqGK inside]
      exact read.trans (hL v w)⟩
  have tg:chartB K (k x) (eAxis 0) (eAxis 0)<0:=by
    rw [chartB_axes,←eqGK inside]
    exact tm
  have proof :=
    c30rTod6_every_original_solved_compact_positive_sharp_double_supplies_the_entire_geometric_maximal_law_of_its_actual_regular_graph_from_its_own_material_clock_and_its_literal_retained_four_tensor
      N Qe A (F.nativeSharp s) P s 0 1 one_pos u uc ad zero Lor O time q w x ws reg
      (fun z hz=>⟨(data z hz).1,(data z hz).2.1,(data z hz).2.2.1,by simpa only [one_pow,one_smul] using (price z hz).1⟩)
      (fun i j=>by simpa only [one_pow,one_smul] using cs i j (gs i j))
      (fun z hz=>by simpa only [one_pow,one_smul] using (price z hz).2)
      inside root
      (by simpa only [one_pow,one_smul] using yes)
      (by simpa only [one_pow,one_smul] using tg)
  have core:
    0<stationaryGraphPressure K Qw (k x) ∧ chartB K (k x) (n x) (n x)= -1 ∧
    chartB K (k x) (n x) (eAxis 0)<0 ∧
    (∀v,chartB K (k x) (n x) (fderiv ℝ k x v)=0) ∧
    actualGraphImmersionMaximalGauge K k n x=0:=by
    simpa only [one_pow,one_smul] using proof
  exact ⟨eq,fun i j=>cs i j (gs i j),fun i j n z hz=>(jet i j n z hz).symm,t₂,
    core.1,core.2.1,core.2.2.2.1,core.2.2.2.2,core.2.2.1⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_extreme_event_reread_keeps_the_same_four_metric_all_local_jets_and_the_physical_Killing_column
#print axioms EMClassification.Tod4.c30rTod5_the_same_retained_native_compact_zero_pays_its_regular_fixed_alpha_geometric_law_in_the_literal_original_product_receiving_room
