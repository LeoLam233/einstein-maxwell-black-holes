import C30RTod5EveryFixedOriginalCausalCoreLiesInTheSameFullyRetainedZeroSwitchRoomBeforeTakingAnyMaximalLimitR2
import C30RTod6TheSameRealUncutPositiveFillingPageReadsItsOwnChosenNativeAtlasAndPhysicalTensorSimultaneouslyOnTheWholeParameterBand
import C30RTod6EveryBoundedDepthWindowOfOneTrueOriginalEndIsWhollyRetainedAtAllAnglesOutsideAllClosedFillingSwitchesOnEverySufficientlyLateCut

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S I J:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Ω" => (ℝ×ℝ)

set_option maxHeartbeats 0 in
/-- Use the *entire* genuinely retained positive head of the given filled
double. All earlier actual comparison cuts, every fixed inner ratio
buffer and every compact interpolation window can consequently use the
same positive-page inclusion and its exact metric chart. There is no
second retained page chosen when the comparison radius changes. -/
theorem c30rTod5_one_actual_native_positive_page_of_the_filled_original_double_reads_all_earlier_comparison_cores_and_every_true_retained_native_metric
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (C₀:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(b c:I→ℝ)(outer:I→Bool)
    (room:∀i,(C₀.room i:Set Q)=(e i).source)(depth:∀i q,C₀.depth i q=(e i q).1)
    (start:∀i,C₀.start i≤b i)(late:∀i,b i+1+Real.log 8<c i)
    (φ:I→ℝ→ℝ)(anti:∀i,StrictAnti (φ i))(one:∀i,φ i (b i)=1)
    (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (side:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
    (scale:∀i,let g:=(c30rTod5PhysicalDepthGap (outer i) (c i) (b i))⁻¹
      let eps:=c30rTod5OriginalRatioScale (outer i) (c i)
      R.hi i=g*(if outer i then 2*eps else 3*eps/4))
    {band:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
    (old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    (∀q:K,q∉R.baseClosed→∀b p,q.val∈(extChartAt CutModel p).source→
      let x:=actualFillingDoubleIncl d b q
      let i:C30RTod5SignedFillIndex H J:=.inl (b,p)
      x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧ ∀s∈band,∀t:ℝ,
        Z.actualTensor s i (C.chart i x)=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,(extChartAt CutModel p) q.val)))→
    ∃P:OpenPartialHomeomorph Q D,
      (P.source={q:Q|∀i,q∈(e i).source→(e i q).1<b i}) ∧
      ∃ keep:P.source⊆K,
        (∀q (qp:q∈P.source),P q=actualFillingDoubleIncl d true ⟨q,keep qp⟩ ∧ 0<d ⟨q,keep qp⟩) ∧
        (∀k:I→ℝ,(∀i,k i<b i)→c30rTod5SameOriginalCut e k⊆P.source) ∧
        ContMDiffOn CutModel CutModel ∞ P P.source ∧ ContMDiffOn CutModel CutModel ∞ P.symm P.target ∧
        ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(j:D→C30RTod5SignedFillIndex H J),
        (∀x,A'.chart x=C.chart (j x))→
        (∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
        (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
        ∀p q,p∈P.source→q∈P.source→q∈(extChartAt CutModel p).source→
          let E:=extChartAt CutModel p
          P q∈(A'.chart (P p)).source ∧ A'.chart (P p) (P q)=E q ∧
          ∀s∈band,∀t:ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,E q))=
            c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,E q)):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro K d D C Z raw
  letI:=C.sameChartedSpace d
  letI:=C.sameDoubleIsManifold d
  let O:={q:Q|∀i,q∈(e i).source→(e i q).1<b i}
  have bc(i:I):b i<c i:=by
    have pos:0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
    linarith only [late i,pos]
  have hi(i:I):R.hi i<1:=by
    have paid:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
      (outer i) (b i) (b i+1) (c i) (lt_add_one _) (late i)
    rw [scale i]
    exact (paid.2.2.2.2.2.2.2.1).trans (paid.2.2.2.2.2.2.2.2.1.trans paid.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨Oo,ok,out⟩:=c30rTod5_the_native_log_head_is_an_open_wholly_old_region_for_the_very_same_filled_cut
    C₀ e b c room depth start bc φ anti one X L A R side hi
  obtain ⟨P,src,read,S,Si,metric⟩:=
    c30rTod6_the_physical_end_tensors_of_one_actual_installed_parameter_band_and_its_prescribed_chart_indices_supply_the_literal_regular_positive_page_and_all_native_metric_reads_simultaneously
      N Qe e c φ X L A R W side old terminal base O Oo ok out raw
  have sourceRead(q:Q)(qp:q∈P.source):q∈O:=by
    rw [←src]
    exact qp
  let keep:P.source⊆K:=fun q qp=>ok (sourceRead q qp)
  have pos(q:Q)(qp:q∈P.source):0<d (⟨q,keep qp⟩:K):=by
    have oq:q∈O:=sourceRead q qp
    change 0<X.radius q
    apply lt_of_le_of_ne (X.rangeRadius q).1
    intro bad
    obtain ⟨i,qi,_⟩:=(X.zeroSection q (ok oq)).mp bad.symm
    have here:(⟨q,ok oq⟩:K)∈R.side i:=by rw [side i];exact qi
    apply out q oq
    unfold C30RTod5ActualSameTruncationShellRoster.baseClosed
    have rad:d (⟨q,ok oq⟩:K)≤R.hi i:=by
      change X.radius q≤R.hi i
      rw [←bad]
      exact ((R.loPositive i).trans (R.loLtHi i)).le
    exact mem_iUnion.mpr ⟨i,here,rad⟩
  refine ⟨P,src,keep,fun q qp=>⟨read q (sourceRead q qp),pos q qp⟩,?_,S,Si,metric⟩
  intro k kb q qK
  rw [src]
  intro i qi
  exact (le_of_not_gt (fun g=>qK (mem_iUnion.mpr ⟨i,qi,g⟩))).trans_lt (kb i)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_native_positive_page_of_the_filled_original_double_reads_all_earlier_comparison_cores_and_every_true_retained_native_metric
