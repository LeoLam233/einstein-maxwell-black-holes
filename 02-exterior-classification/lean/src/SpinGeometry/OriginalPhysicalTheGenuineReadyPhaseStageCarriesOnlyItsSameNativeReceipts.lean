import C30RSeatSpin.OriginalPhysicalTheSameCofinalPhysicalDoubleAndEarlyActualCutContinueFromTheirNativeOneAngleAndLapseR3
import C30RSeatSpin.OriginalPhysicalTheSameTrueHarmonicComparisonSpherePaysItsAbsoluteAffineAngleFromItsOwnLapseAndTemporalSlotsR2
import C30RTod5EveryActualRetainedHarmonicComparisonSpherePaysItsNativeLapseOnTheSameCompactSolutions
import C30RTod5TheSameCofinalComparisonCutMeetsAllTrueOuterAndInnerPhysicalRadiusPricesAndKeepsItsWholeMarkedSphereR2
import C30RSeatSpin.OriginalPhysicalTheSameActualRetainedFilledPageSuppliesItsOriginalComparisonLAndAllTrueUnchangedContactRoomsR6
import C30RSeatSpin.OriginalPhysicalTheFixedOuterComparisonRoomPaysOneTrueKillingObserverBoundThroughTheZeroSharpParameterR2
import C30RTod5EveryActuallySolvedSharpPhysicalOuterPageHasOneUniformHeightOnItsOriginalHarmonicAnnulusAcrossTheWholePositiveBandR3
import C30RSeatSpin.OriginalPhysicalTheTwoActualInnerMaterialClocksPayTheirOwnAbsoluteNativeAngles
import C30RTod6TheBareOriginalUnitExteriorCarriesOneSolvedOldBookAndEveryRealPositiveCofinalFillingWithItsOwnMaterialFiniteEndPrices
namespace EMClassification.Tod4

open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory ContinuousLinearMap Metric
open C30RSeatEnds ClassificationInput WedgeEdge Tod3.Recovery Tod3.SpinWeak Tod3.StationaryPrimitive
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

universe mu su
variable {M:Type mu}{S:Type su}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace ST M][ChartedSpace SM S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod2CommonPhaseDataOriginalOrbitChart : ChartedSpace SM Q := H.actualOrbitChartedSpace
local instance c30rTod2CommonPhaseDataOriginalOrbitManifold : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold


/-! Exactly the data shared by the fixed-band receiver and the genuine
shrinking-band diagonal. The type does not select or solve another
filling, compare new metrics, or assert an existence theorem. -/

section TrueStages
variable {I':Type*}[Fintype I'][Fintype (Option I')]{Y':I'→Type*}
  [∀i,TopologicalSpace (Y' i)][∀i,CompactSpace (Y' i)]
local notation "OIdx" => Option I'
local notation "OAng" => C30RTod5SharpRimAngle Y'
local notation "Tags" => Sigma OAng

abbrev c30rTod2ReadyActualPhaseCut
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y')(c:OIdx→ℝ):Set Q :=
  c30rTod5SameOriginalCut B.log c

structure C30RTod2ReadyActualPhase
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y')
    (L:(ℝ×Ω)≃L[ℝ]SM)(δ:ℝ)(old:Bool×Q)(terminal:Tags)
    (κ:I'→ℝ)
    (G':letI : ∀j:OIdx,ChartedSpace (C30RTod5SharpRimVectorModel j) (OAng j):=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels
       (V:=C30RTod5SharpRimVectorModel (I:=I')) OAng)
    (b c h:OIdx→ℝ)(q₀:Q)(Tcore:ℝ) where
  φ : OIdx→ℝ→ℝ
  plog : OIdx→OpenPartialHomeomorph ℝ ℝ
  v : OIdx→ℝ
  X : C30RTod5SamePhysicalCutRadius B.log c φ
  A : ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)) Q Tags Ω
  R : C30RTod5ActualSameTruncationShellRoster A L OIdx
  cap : C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ))
  W : C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ))
  Cstart : ∀i,b i+1+Real.log 8<c i
  ratio : ∀i x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
    plog i x=v i*(Real.exp (σ*x)-Real.exp (σ*c i))
  radial : ∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
    (plog i).source=Ioi (b i) ∧ ∀x,plog i x=φ i x
  scales : ∀i,
    let g:=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹
    let ε:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)
    R.lo i=g*(if c30rTod5IsOriginalAFLabel i then ε else ε/4) ∧
    R.hi i=g*(if c30rTod5IsOriginalAFLabel i then 2*ε else 3*ε/4) ∧
    R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*ε/2 else ε)
  label : R.label=Sigma.fst
  sides : ∀i,R.side i=Subtype.val ⁻¹' (B.log i).source
  sourceRead : ∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log plog B.angle j).source
  entryRead : ∀j q,q∈(A.terminal j).source→
    ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log plog B.angle j q.val
  targetRead : ∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart B.log plog B.angle j).target
  gapRead : ∀i s,φ i s=cap.gapUnits i*(if c30rTod5IsOriginalAFLabel i then
    Real.exp (c i)-Real.exp s else Real.exp (-s)-Real.exp (-c i))
  switchInside : ∀i,R.hiOpen i<1
  polar : letI : ∀j:OIdx,ChartedSpace (C30RTod5SharpRimVectorModel j) (OAng j):=B.ch;∀s∈Icc δ (1:ℝ),∀j:OAng none,
    let n:=fun β:Ω=>((Homeomorph.ulift:OAng none≃ₜActualEndUnitSphere) ((B.angle none j).symm β)).val
    ∀β∈(B.angle none j).target,DifferentiableAt ℝ n β ∧
      ∀r:ℝ,∀a w:ℝ×Ω,
      let E:=fderiv ℝ (fun z:ℝ×Ω=>z.1 • n z.2) (r,β)
      inner ℝ (E a) (E w)=a.1*w.1+r^2*cap.γ ⟨none,j⟩ (s,β) a.2 w.2
  capRates : ∀i,cap.kind i=i.elim .asymptoticallyFlat (fun i=>if κ i=0 then .degenerate else .nondegenerate) ∧
    cap.κ i=i.elim 0 κ ∧ cap.scale i=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i) ∧
    cap.gapUnits i=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹ ∧
    cap.timeUnits i=(if c30rTod5IsOriginalAFLabel i then N.a else 1)
  capFields : letI : ∀j:OIdx,ChartedSpace (C30RTod5SharpRimVectorModel j) (OAng j):=B.ch;∀j z,cap.Γ j z=G'.capGamma B.angle j z ∧ cap.γ j z=G'.capScreen B.angle j z ∧
    cap.Y j z=G'.capY B.angle j z ∧ cap.W j z=G'.capW B.angle j z
  installed : ∀j,W.model j=cap.producesIntrinsicCaps.writtenModel j
  reference : q₀∈c30rTod2ReadyActualPhaseCut B c
  P : OpenPartialHomeomorph Q (ActualFillingDouble (X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)))
  source : P.source={q:Q|∀i,q∈(B.log i).source→(B.log i q).1<b i}
  ret : P.source⊆c30rTod2ReadyActualPhaseCut B c
  incl : ∀q (qp:q∈P.source),P q=actualFillingDoubleIncl (X.radius∘Subtype.val) true ⟨q,ret qp⟩ ∧
    0<X.radius q
  keep : ∀k:OIdx→ℝ,(∀i,k i<b i) → c30rTod2ReadyActualPhaseCut B k⊆P.source
  smoothP :
    let d:=X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    ContMDiffOn CutModel CutModel ∞ P P.source
  smoothInverse :
    let d:=X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    ContMDiffOn CutModel CutModel ∞ P.symm P.target
  j : ActualFillingDouble (X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q))→C30RTod5SignedFillIndex H Tags
  valid : ∀x,x∈((A.closedWrittenDoubleCover.repackNative L).chart (j x)).source
  A' : ActualSpatialMetricAtlas (ActualFillingDouble (X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)))
  frameTag : ∀x,A'.chart x=(A.closedWrittenDoubleCover.repackNative L).chart (j x)
  coreTag : ∀(q:c30rTod2ReadyActualPhaseCut B c) (s:Bool),0<X.radius q.val→
    j (actualFillingDoubleIncl (X.radius∘Subtype.val) s q)=.inl (s,q.val)
  volumeGram : ∀x y,A'.metric x y=actualFillingAdaptedSpatialMetric ((W.actualWholePhysicalFill old terminal).actualTensor 1 (j x) y)
  F : C30RTod5ActualSameFillingSharpFamily A'
  readAll : ∀s∈Icc δ (1:ℝ),∀x y,F.G s x y=(W.actualWholePhysicalFill old terminal).actualTensor s (j x) y
  joint : ∀x a b,ContDiffOn ℝ ∞ (fun z:ℝ×SM=>F.G z.1 x z.2 a b) (Icc δ 1×ˢ(A'.chart x).target)
  lor : ∀s∈Icc δ (1:ℝ),∀x y,y∈(A'.chart x).target→∃J:ST≃L[ℝ]ST,∀a b,
    actualFillingPair4 (F.G s x y) a b=graphMinkowskiPair (J a) (J b)
  U : ∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val
  observerFormula : ∀s:Icc δ (1:ℝ),∀x y,(U s).v x y=
    (1-R.observerJoinCoefficient ((A'.chart x).symm y)) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 x y)+
      R.observerJoinCoefficient ((A'.chart x).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s.val x y)
  Uc : ∀x y,y∈(A'.chart x).target→Continuous (fun s:Icc δ (1:ℝ)=>(U s).v x y)
  outer : ∃p,∀s:Icc δ (1:ℝ),let y:=A'.chart p p;let G:=F.G s.val p y
    (U s).v p y=c30rTod5ActualUnitTimeSpatialColumn G ∧ (G⁻¹) 0 0<0 ∧ G 0 0<0
  t : ℝ
  paths : ∀s:Icc δ (1:ℝ),∀x,
    let p₀:=actualFillingDoubleIncl (X.radius∘Subtype.val) true ⟨q₀,reference⟩
    C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-t,p₀) (0,x) ∧
    C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (t,p₀)
  earlyPaths : ∀b:Bool,∀s:Icc δ (1:ℝ),∀q:c30rTod2ReadyActualPhaseCut B c,q.val∈c30rTod2ReadyActualPhaseCut B h→
    let p₀:=actualFillingDoubleIncl (X.radius∘Subtype.val) b ⟨q₀,reference⟩
    let x:=actualFillingDoubleIncl (X.radius∘Subtype.val) b q
    C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-Tcore,p₀) (0,x) ∧
    C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (Tcore,p₀)
  u₁ : (ActualFillingDouble (X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)))→ᵇℝ
  seed :
    let d:=X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    C30RTod5ActualNormalizedSharpZero F (actualFillingDoubleIncl d true ⟨q₀,reference⟩) 1 u₁
  reg :
    let d:=X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    ∀p∈P.source,∀q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A'.chart (P p)).source ∧ A'.chart (P p) (P q)=extChartAt CutModel p q ∧
      ∀s∈Icc δ (1:ℝ),∀t:ℝ,(F.nativeSharp s).metricAt 0 (P p)
        (actualAxisRepack.symm (t,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,(extChartAt CutModel p) q))

end TrueStages

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod2ReadyActualPhase
