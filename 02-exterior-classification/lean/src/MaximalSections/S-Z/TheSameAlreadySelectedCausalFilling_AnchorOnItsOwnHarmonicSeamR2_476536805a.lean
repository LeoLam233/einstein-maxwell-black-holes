
import C30RTod5TheActualZeroShiftOuterCapAnchorsTheTrueKillingAndFutureObserverInEveryOriginalChartR2
import C30RTod5TheSameChosenClosedSharpCausalBookRetainsItsOwnMovingComparisonFutureColumnAtEveryActualPoint

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S I T E:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable [Fintype I][NormedAddCommGroup E][NormedSpace ℝ E]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
local notation "OrbitQ" => C30RBase H
local instance : ChartedSpace SpaceModel OrbitQ := H.actualOrbitChartedSpace

/-- The exact harmonic terminal sphere really contributes a point
on the pure outer cap. It anchors the previously selected future
column on the very same physical continuation atlas. -/
theorem c30rTod5_the_actual_harmonic_seam_anchors_the_literal_future_observer_of_the_same_already_chosen_sharp_filling
    (e:∀i,OpenPartialHomeomorph OrbitQ (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (i₀:I)(y₀:Y i₀)(yT:(c i₀,y₀)∈(e i₀).target)
    (apart:Pairwise (Disjoint on (fun i=>(e i).source)))
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→OrbitQ)) OrbitQ T E)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)(R:C30RTod5ActualSameTruncationShellRoster A L I)
    (side:R.side i₀=Subtype.val ⁻¹' (e i₀).source)
    (δ:ℝ)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
    (P:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
    (wm:W.model=P.producesIntrinsicCaps.writtenModel)(af:P.kind i₀=.asymptoticallyFlat)
    (old:Bool×OrbitQ)(terminal:T):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let B:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel B:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    ∀ (j:B→C30RTod5SignedFillIndex H T)(hj:∀p,p∈(C.chart (j p)).source)
      (A':ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A')
      (U:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val),
    (∀p,A'.chart p=C.chart (j p))→
    (∀s∈Icc δ (1:ℝ),∀ p y,F.G s p y=Z.actualTensor s (j p) y)→
    (∀s:Icc δ (1:ℝ),∀p y,(U s).v p y=
      (1-R.observerJoinCoefficient ((A'.chart p).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
        R.observerJoinCoefficient ((A'.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s.val p y))→
    ∃p:B,∀s:Icc δ (1:ℝ),
      let y:=A'.chart p p
      let G:=F.G s.val p y
      (U s).v p y=c30rTod5ActualUnitTimeSpatialColumn G ∧ (G⁻¹) 0 0<0 ∧ G 0 0<0:=by
  classical
  intro K d B C cs Z j hj A' F U cj same cur
  let q:OrbitQ:=(e i₀).symm (c i₀,y₀)
  have qs:q∈(e i₀).source:=(e i₀).map_target yT
  have qe:e i₀ q=(c i₀,y₀):=(e i₀).right_inv yT
  have qK:q∈K:=by
    intro bad
    obtain ⟨i,is,id⟩:=mem_iUnion.mp bad
    have same:i=i₀:=by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) is qs
    subst i
    rw [qe] at id
    exact (lt_irrefl _) id
  let q':K:=⟨q,qK⟩
  have r:d q'=0:=(X.zeroSection q qK).mpr ⟨i₀,qs,congrArg Prod.fst qe⟩
  have Q:q'∈R.side i₀:=by rw [side];exact qs
  have top:d q'<R.hiOpen i₀:=by
    rw [r]
    exact ((R.loPositive i₀).trans (R.loLtHi i₀)).trans (R.hiLtOpen i₀)
  obtain ⟨k,lab,src⟩:=R.nativeRoom i₀ q' Q top
  let x:=actualFillingDoubleIncl d true q'
  have xs:x∈(C.chart (.inr k)).source:=by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr k)).source
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr k)]
    exact src
  have Xc:x∈R.physicalRoom (.cap k):=by
    change x∈(C.chart (.inr k)).source ∧ q'∈R.side (R.label k) ∧ d q'<R.lo (R.label k)
    rw [lab,r]
    exact ⟨xs,Q,R.loPositive i₀⟩
  obtain ⟨χ,neg⟩:=c30rTod5_the_actual_asymptotically_flat_cap_provides_both_same_physical_time_signs_and_its_exact_clock_observer
    P W wm old terminal k (lab.symm ▸ af) x Xc (j x) (hj x)
  refine ⟨x,?_⟩
  intro s y G
  have inv:(A'.chart x).symm y=x:=(A'.chart x).left_inv (A'.memSource x)
  refine ⟨?_,?_⟩
  · rw [cur s x y,inv,χ,sub_self,zero_smul,one_smul,zero_add]
  · change ((F.G s.val x y)⁻¹) 0 0<0 ∧ F.G s.val x y 0 0<0
    rw [same s.val s.property x y,show y=C.chart (j x) x from
      congrArg (fun g:OpenPartialHomeomorph B SpaceModel=>g x) (cj x)]
    exact neg s.val s.property

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_harmonic_seam_anchors_the_literal_future_observer_of_the_same_already_chosen_sharp_filling
