import C30RTod6TheOneActuallyInstalledSharpBandCapAndItsOwnUnitSectionProvideTheTrueThreePositiveEndRankRowsAndBothWholeTerminalAreaIdentitiesInEachMeasuredChart
import C30RTod6OneTrueOriginalRimOfEachOrdinaryOrMixedPositiveEndControlsTheWholeActualSharpSolutionOnEveryLaterPhysicalDoubleUniformlyOverTheTraversalParameter
namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds ClassificationInput WedgeEdge ContinuousLinearMap
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {J:Type*}[Fintype J]{Y:J→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option J
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=J))
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "Q" => (C30RBase H)
local instance c30rTod6ActualFillingBookOrbitChart {C:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase C):=C.actualOrbitChartedSpace

/-- A single compact reference rim of the *same* joined double controls the entire
positive end on both pages of every later physical solve.  The angular input of each
filling is a chart read of its one deformed field G' in the already registered book. -/
def C30RTod6OnePositiveEndOfTheActualSharpFillingHasUniformHeightFromItsTrueReferenceRim
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(k:J)(κ:ℝ)
    (Walls:ActualGraphNativeLogClockCollars Q Idx)(d₀ start:ℝ)
    (G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ) : Prop :=
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
    letI(j:J):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:J):ChartedSpace Ω (Y j):=book.ch (some j)
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) trace
    let e:=book.log
    let θ:=book.angle
    let i:Idx:=some k
    ∃ b:ℝ, max start (Walls.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Ang i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
      (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Ang k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
      (Pcap:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (one:1∈band)(ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    (letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=Pcap.producesIntrinsicCaps.writtenModel j)→Pcap.kind i=.nondegenerate→
    Pcap.timeUnits i=1→Pcap.κ i=κ→Pcap.scale i=4*Real.exp (-c i)→R.lo i=Pcap.gapUnits i*(4*Real.exp (-c i))/4→R.hi i=3*Pcap.gapUnits i*(4*Real.exp (-c i))/4→
    (∀(x:Y k)(t:ℝ)(v:Ω),v∈(book.angle (some k) x).target→t∈band→
       let j:Aw:=⟨some k,x⟩
       Pcap.Γ j (t,v)=G'.capGamma book.angle j (t,v) ∧ Pcap.γ j (t,v)=G'.capScreen book.angle j (t,v) ∧
          Pcap.Y j (t,v)=G'.capY book.angle j (t,v))→
    ∀(old:Bool×Q)(terminal:Σk,Ang k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,Ang k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀(dir:C30RTod5PhysicalFutureAffineColumn A' F ss),
    (∃p:D,let y:=A'.chart p p;let G:=(F.nativeSharp ss).metricAt 0 p;let z:=actualFillingNativeADMRead p y
       let W':=actualAxisRepack.symm ((1:ℝ),dir.v p y)
       chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W' (eAxis 0)<0)→
    ∀B₀:ℝ,
    (∀x∈D₀,(e i x.val.2.val).1=b→
       C30RTod5TrueSharpFilledTimelikeChain A' F ss dir (-B₀,base) (0,x) ∧
       C30RTod5TrueSharpFilledTimelikeChain A' F ss dir (0,x) (B₀,base))→
    ∀x∈D₀,|u x|≤B₀+5*r₀^(1/2:ℝ)

/-- Unit parameter is the same measured angular book on each real inner end. -/
theorem c30rTod6_the_unit_parameter_of_the_same_sharp_screen_book_is_exactly_its_original_inner_screen
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ)(j:J)(y:Ang (some j)),
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun k:Idx=>k.isSome) trace
    G'.Γ (some j) 1 y=G.Γ (some j) 1 y ∧ G'.γ (some j) 1 y=G.γ (some j) 1 y ∧ G'.Yfield (some j) 1 y=G.Yfield (some j) 1 y:=by
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
  intro G trace j y G'
  have l:actualAngularCapJitter (1:ℝ)=0:=by norm_num [actualAngularCapJitter]
  have f(x e m w:ℝ):actualAngularCapCanonicalFactor 1 x e m w=1:=by
    have t:actualAngularCapCanonicalD 1 x e m w=1:=by unfold actualAngularCapCanonicalD;ring
    simp [actualAngularCapCanonicalFactor,t,l]
  simp [G',c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,f,l,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,zero_mul,sub_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_unit_parameter_of_the_same_sharp_screen_book_is_exactly_its_original_inner_screen
