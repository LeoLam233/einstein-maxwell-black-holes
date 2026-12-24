import C30RTod6TheOneActuallyInstalledSharpBandCapAndItsOwnUnitSectionProvideTheTrueThreePositiveEndRankRowsAndBothWholeTerminalAreaIdentitiesInEachMeasuredChart
import C30RTod5EachRealClosedPhysicalShoulderHasItsOwnStationarySourceAndItsTrueEndAngularReceivingChart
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
local instance c30rTod6PhysicalSwitchRimChartGW {C:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase C):=C.actualOrbitChartedSpace

def C30RTod6TheOneActualPositiveCapHasItsOwnPhysicalSwitchAtEveryParameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(k:J)(κ:ℝ)
    (G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ) : Prop :=
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
    letI(j:J):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:J):ChartedSpace Ω (Y j):=book.ch (some j)
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) trace
    let e:=book.log
    let θ:=book.angle
    let i:Idx:=some k
    ∃ ε₀>0,∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
      (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Ang k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (one:1∈band)(ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→c30rTod5OriginalRatioScale false (c i)<ε₀→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    (letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)→
    R.label=Sigma.fst→(∀s,p i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind i=.nondegenerate→
    P.timeUnits i=1→P.κ i=κ→P.scale i=c30rTod5OriginalRatioScale false (c i)→R.lo i=P.gapUnits i*P.scale i/4→R.hi i=3*P.gapUnits i*P.scale i/4→
    (∀(a:Y k)(t:ℝ)(v:Ω),v∈(book.angle (some k) a).target→t∈band→
       let j:Aw:=⟨some k,a⟩
       P.Γ j (t,v)=G'.capGamma book.angle j (t,v) ∧ P.γ j (t,v)=G'.capScreen book.angle j (t,v) ∧
          P.Y j (t,v)=G'.capY book.angle j (t,v))→
    ∀(old:Bool×Q)(terminal:Σk,Ang k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let Z:=W.actualWholePhysicalFill old terminal
    ∀(x:D),x.val.2∈R.side i→R.lo i≤d x.val.2→d x.val.2≤R.hi i→
        ∃j:Ang i,(book.log i x.val.2.val).2∈(book.angle i j).source ∧
          let y:=C.chart (.inr ⟨i,j⟩) x
          let v:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨i,j⟩ (ss,y)))
          actualFillingPair4 (Z.actualTensor ss (.inr ⟨i,j⟩) y) v v<0

/-- At a positive terminal, it is the cap's own installed drift, in the very
same space/time and angular units, that gives the already measured negative rate. -/
theorem c30rTod6_the_true_installed_positive_phase_reader_is_its_own_angular_column_in_the_same_units
    {K:Set Q}{d:K→ℝ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}{A:ActualFillingOriginalInteriorAndTerminalCharts d Q Aw Ω}
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx){band:Set ℝ}(P:C30RTod5OriginalAngularCapSeed R band)
    (lab:R.label=Sigma.fst)(k:J)(kind:P.kind (some k)=.nondegenerate)(clock:P.timeUnits (some k)=1)
    (j:Ang (some k))(s:ℝ)(y:SpaceModel):
    P.producesIntrinsicCaps.drift ⟨some k,j⟩ (s,y)=P.Y ⟨some k,j⟩ (s,(L.symm y).2):=by
    let m:Aw:=⟨some k,j⟩
    have idx:R.label m=some k:=congrFun lab m
    change P.timeUnits (R.label m) •
      (match P.kind (R.label m) with
       | .asymptoticallyFlat=>0
       | .nondegenerate=>P.Y m (s,(L.symm y).2)
       | .degenerate=>_) = P.Y m (s,(L.symm y).2)
    rw [idx,kind,clock]
    simp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_true_installed_positive_phase_reader_is_its_own_angular_column_in_the_same_units
