import C30RTod5TheActualChargedExtremeEndOnItsOriginalCapRosterPaysItsWholeClosedShoulderOnTheSameAllParameterPhysicalFillings
import C30RTod6TheActualCountedPositiveGravityMemberOfTheSameSharpFillingPaysItsOriginalCorotatingTimeDirectionEverywhereOnTheClosedShoulderAtAllParametersWithoutSeparatelySuppliedWritersR2
namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod5RegisteredOriginalExtremeShoulderOrbitChart {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualGZCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualGZCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin
local notation "Aw" => (Sigma (C30RTod5SharpRimAngle EndY))
set_option maxHeartbeats 0 in
theorem c30rTod5_each_extreme_member_of_the_same_counted_physical_roster_pays_its_actual_closed_shoulder_on_the_original_parameter_family [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (D:PhysicalReferenceForOneOriginalMark R₀ i)
    (original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(k0:κ=0)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    ∀(G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ),
      (let G':=(c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun k:Idx=>k.isSome) trace);∀y,G'.Γ (some i) 1 y=X.Γ y ∧ G'.γ (some i) 1 y=X.γ y ∧ G'.Yfield (some i) 1 y=X.Y y ∧ G'.Wfield (some i) 1 y=X.W y)→
      (∀y,Tendsto (fun s:ℝ=>let q:=j₀ s y;(Qe.a q,Qe.b q,Qe.ψ q)) atTop (𝓝 (trace (some i) y)))→
      let G':=(c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun k:Idx=>k.isSome) trace)
      ∃η>0, ∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius book.log c φ)
      (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut book.log c→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx){band:Set ℝ}
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N₀ Qe A L R band)
      (one:1∈band)(bandIn:band⊆Icc (0:ℝ) 1)
      (g:ℝ)(gp:0<g)(late:c30rTod5OriginalRatioScale false (c (some i))<η),
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart book.log p book.angle j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart book.log p book.angle j q.val)→
    R.label=Sigma.fst→
    (∀t,p (some i) t=g*(Real.exp (-t)-Real.exp (-(c (some i)))))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
    P.kind (some i)=.degenerate→P.gapUnits (some i)=g→P.timeUnits (some i)=1→
    P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i))→
    R.lo (some i)=g*c30rTod5OriginalRatioScale false (c (some i))/4→
    R.hi (some i)=3*g*c30rTod5OriginalRatioScale false (c (some i))/4→
    (∀j w,P.Γ j w=G'.capGamma book.angle j w ∧ P.γ j w=G'.capScreen book.angle j w ∧
      P.Y j w=G'.capY book.angle j w ∧ P.W j w=G'.capW book.angle j w)→
    ∀ old terminal,C30RTod5OneActualClosedShoulderPaysItsPhase N₀ Qe (B:=book) P W old terminal (some i):=by
  classical
  let ch:=book.ch (some i)
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase physical G trace fld limit G'
  rcases physical with ordinary|bothMixed
  · obtain ⟨up,T,u,V,nm,model,tp,per,_,_,branch⟩:=ordinary
    rcases branch with ⟨_,pow⟩|⟨good,_⟩
    · subst κ
      have zread:∀s>l,∀y,(N₀.product (0,(book.log (some i)).symm (s,y))).val=j₀ s y:=by
        rw [same]
        exact zero
      have work:=c30rTod5_the_same_charged_cap_already_in_the_actual_four_type_roster_pays_its_closed_shoulder_where_its_true_unmodified_kernel_is_used
        R₀ N₀ Qe qa qb qψ F i D up T tp ⟨T,tp,per⟩ book u V nm model cycles j₀ (trace (some i)) limit l zread
        G trace X rfl pow
      exact work fld
    · exact ((ne_of_gt good) k0).elim
  · have mixed {Z:Type uM}[TopologicalSpace Z](m:↥i.val≃ₜZ)
          (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_}
            adm N₀ Qe R₀ i U.chart ch l m D κ X phase (book.angle (some i))):False:=by
        obtain ⟨_,_,_,kp,_⟩:=h
        exact (ne_of_gt kp) k0
    exfalso
    rcases bothMixed with full|part
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_extreme_member_of_the_same_counted_physical_roster_pays_its_actual_closed_shoulder_on_the_original_parameter_family
