import C30RTod5TheSameCountedExtremeComparisonHeadAlsoPaysItsActualClosedAndRetainedPowerCoversAndItsTrueAngularDensitiesR2
import C30RTod5TheSameTwoPhysicalExtremeShouldersAndBothStrictlyRetainedPagesSupplyTheWholeSolvedHeightOnOneOriginalFixedRimR2
import C30RTod5TheSameInstalledExtremePureCapPaysItsOwnTwoDensitiesDirectlyFromItsAlreadyCheckedWrittenRankR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds WedgeEdge
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.RestHarmonic
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod5WholeExtremePowerHeightConsumerOrbitChart
    {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R₀.sectionSet
private abbrev c30rTod5WholeExtremePowerHeightConsumerCarrier (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := ↥i.val
local notation "EndY" => c30rTod5WholeExtremePowerHeightConsumerCarrier R₀
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=Ix)
local notation "Aw" => Sigma Ang
private abbrev c30rTod5DefaultOptionalFiniteRosterOfHeightConsumer {I:Type*}[Fintype I]: Fintype (Option I):=inferInstance

set_option maxHeartbeats 0 in
/-- One early actual sphere of the same original extreme end controls the
height of every later physical sharp solution. The pure cap, the closed
shoulders and both unchanged pages obtain their own tests from the one
original Gaussian book, with no auxiliary curvature or angle hypotheses. -/
theorem c30rTod5_the_same_true_installed_extreme_end_measures_every_solved_height_from_one_fixed_original_rim_using_its_exact_nonpure_frames
    [Fintype Ix][rosterFinite:Fintype Idx](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    (C₀:ActualGraphNativeLogClockCollars Q Idx)
    (room:∀i,(C₀.room i:Set Q)=(B.log i).source)(depth:∀i,C₀.depth i=fun q=>(B.log i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (i:Ix)[CompactSpace ↥i.val](ref:PhysicalReferenceForOneOriginalMark R₀ i)(l bMin:ℝ)
    (man:letI:ChartedSpace Ω ↥i.val:=B.ch (some i); IsManifold PC ∞ ↥i.val):
    letI:=B.ch
    letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
    letI:=man
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (tre:∀i:Idx,Ang i→ℝ×ℝ×ℝ)(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=↥i.val) N Qe (B.log (some i)) ref.P l)
      (phys:C30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry N Qe R₀ i ref (B.log (some i)) l head X₀ (tre (some i))),
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) tre
    (∀y,G.Γ (some i) 1 y=X₀.Γ y ∧ G.γ (some i) 1 y=X₀.γ y ∧
      G.Yfield (some i) 1 y=X₀.Y y ∧ G.Wfield (some i) 1 y=X₀.W y)→
    (∀y,G'.Γ (some i) 1 y=G.Γ (some i) 1 y ∧ G'.γ (some i) 1 y=G.γ (some i) 1 y ∧
      G'.Yfield (some i) 1 y=G.Yfield (some i) 1 y ∧ G'.Wfield (some i) 1 y=G.Wfield (some i) 1 y)→
    ∀(η:ℝ),0<η→(∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band),
    (1:ℝ)∈band→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)→
    R.label=Sigma.fst→
    (∀t,p (some i) t=P.gapUnits (some i)*(Real.exp (-t)-Real.exp (-(c (some i)))))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
    P.kind (some i)=.degenerate→P.timeUnits (some i)=1→P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i))→
    R.lo (some i)=P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4→
    R.hi (some i)=3*P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4→
    (∀j w,P.Γ j w=G'.capGamma B.angle j w ∧ P.γ j w=G'.capScreen B.angle j w ∧
      P.Y j w=G'.capY B.angle j w ∧ P.W j w=G'.capW B.angle j w)→
    ∀(s:ℝ),s∈band→s∈Icc (0:ℝ) 1→∀(old:Bool×Q)(terminal:Aw),
      let K:=c30rTod5SameOriginalCut B.log c
      let d:=X.radius∘(Subtype.val:K→Q)
      let F:=ActualFillingDouble d
      (∀(x:F)(a:Ang (some i))(q:Bool×Q),x∈R.physicalRoom (.switch ⟨some i,a⟩ q)→
        R.lo (some i)≤d x.val.2→d x.val.2≤R.hi (some i)→
        c30rTod5OriginalRatioScale false (c (some i))<η→
        C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal (some i) s x) ∧
      (∀x:F,x.val.2.val∈(B.log (some i)).source→x.val.2∈R.side (some i)→
        R.hi (some i)<d x.val.2→Real.exp (-((B.log (some i)) x.val.2.val).1)<η→
        C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal (some i) s x))→
    ∃b:ℝ,max bMin (max l (C₀.start (some i)))<b ∧ B.base (some i)<b ∧
      let rim:=(B.log (some i)).symm '' ({b}×ˢ(univ:Set ↥i.val))
      IsCompact rim ∧
      (∀a∈(B.log (some i)).source,(B.log (some i) a).1=b→a∈rim) ∧
      ∀(c bcut:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
        (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
        (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
        (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
        (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band),
      (1:ℝ)∈band→b+Real.log 4<c (some i)→b≤bcut (some i)→
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)→
      (∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹'
           (c30rTod5PhysicalRimChart B.log p B.angle j).target)→
      R.side (some i)=Subtype.val ⁻¹' (B.log (some i)).source→R.label=Sigma.fst→
      (∀s,φ (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))→
      (p (some i)).source=Ioi (bcut (some i))→
      (∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))→
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind (some i)=.degenerate→
      P.timeUnits (some i)=1→P.scale (some i)=4*Real.exp (-(c (some i)))→
      R.lo (some i)=P.gapUnits (some i)*(4*Real.exp (-(c (some i))))/4→
      R.hi (some i)=3*P.gapUnits (some i)*(4*Real.exp (-(c (some i))))/4→
      (∀j w,P.Γ j w=G'.capGamma B.angle j w ∧ P.γ j w=G'.capScreen B.angle j w ∧
         P.Y j w=G'.capY B.angle j w ∧ P.W j w=G'.capW B.angle j w)→
      ∀s:ℝ,s∈band→s∈Icc (0:ℝ) 1→∀(old:Bool×Q)(terminal:Aw),
      let K:=c30rTod5SameOriginalCut B.log c
      let d:=X.radius∘(Subtype.val:K→Q)
      let D:=ActualFillingDouble d
      let C:=A.closedWrittenDoubleCover.repackNative L
      letI:=C.sameChartedSpace d
      letI:=C.sameDoubleIsManifold d
      let Z:=W.actualWholePhysicalFill old terminal
      let D₀:Set D:={x|x.val.2.val∈(B.log (some i)).source ∧ b≤(B.log (some i) x.val.2.val).1}
      ∀[T2Space D][PreconnectedSpace D]
        (A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
      C30RTod5ActualNormalizedSharpZero F base s u→
      (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
      ∀(j:D→C30RTod5SignedFillIndex H Aw),
      (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G s x y=Z.actualTensor s (j x) y)→
      ∀B₀:ℝ,(∀x∈D₀,(B.log (some i) x.val.2.val).1=b→|u x|≤B₀)→
      ∀x∈D₀,|u x|≤B₀+17*(Real.exp (-(B.log (some i) x.val.2.val).1))^(-(1/2:ℝ)):=by
  classical
  have enumEq:rosterFinite=c30rTod5DefaultOptionalFiniteRosterOfHeightConsumer (I:=Ix):=Subsingleton.elim _ _
  subst rosterFinite
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
  letI:IsManifold PC ∞ ↥i.val:=man
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  intro G tre X₀ h phys G' orig atOne η ηp frames
  let start:=max (B.base (some i)) (max bMin (max l (C₀.start (some i))))
  have tail(t:ℝ)(ht:start<t)(y:↥i.val):(t,y)∈(B.log (some i)).target:=by
    rw [B.target]
    exact ⟨(le_max_left _ _).trans_lt ht,mem_univ _⟩
  obtain ⟨b,early,sm,rimC,rimRead,pay⟩:=
    c30rTod5_the_true_closed_shoulders_and_unchanged_extreme_pages_pay_their_whole_solved_height_on_the_same_fixed_original_reference_sphere
      (J:=Ang) N Qe C₀ B.log room depth sep (some i) η start ηp tail
  have bA:max bMin (max l (C₀.start (some i)))<b:=(le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt early)
  have bB:B.base (some i)<b:=(le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt early)
  refine ⟨b,bA,bB,?_⟩
  intro rim
  refine ⟨rimC,rimRead,?_⟩
  intro c bcut p φ X L A R band P W one late deep dom rd cod side label gapCut ps prad install kind time scale lo hi fields s sb ss old terminal
  have smScale:c30rTod5OriginalRatioScale false (c (some i))<η:=by
    apply lt_trans _ sm
    change 4*Real.exp (-(c (some i)))<Real.exp (-b)
    rw [show (4:ℝ)*Real.exp (-(c (some i)))=Real.exp (Real.log 4-c (some i)) by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]]
    exact Real.exp_lt_exp.mpr (by linarith only [late])
  have angular:∀(a:Ang (some i)),let j:Aw:=⟨some i,a⟩
    ∀z∈Prod.snd '' (A.terminal j).target,
      C30RTod5BothWrittenCapDensitiesCancelAt
        (fun y=>P.Γ j (s,y)) (fun y=>P.γ j (s,y)) (fun y=>P.Y j (s,y)) (fun y=>P.W j (s,y)) z:=
    c30rTod5_the_same_installed_extreme_cap_pays_its_two_pure_densities_from_its_already_checked_exact_angular_rank
      R₀ B i c p φ X L A R band P cod G tre s fields X₀ orig atOne (phys.pure s ss)
  have pair:=frames c p φ X L A R band P W one dom rd label prad install kind time scale lo hi fields s sb ss old terminal
  intro K d D C Z D₀ tst pre
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  apply pay c bcut p B.angle φ X L A R band P W s sb late deep dom rd side label gapCut ps prad install kind time scale lo angular old terminal
  · intro x hx a q source rl rh
    exact pair.1 x a q source rl rh smScale
  · intro x hx hi
    have inside:x∈D₀:=interior_subset hx
    have inSide:x.val.2∈R.side (some i):=by rw [side];exact inside.1
    have small:Real.exp (-((B.log (some i)) x.val.2.val).1)<η:=
      (Real.exp_le_exp.mpr (neg_le_neg inside.2)).trans_lt sm
    exact pair.2 x inside.1 inSide hi small

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_installed_extreme_end_measures_every_solved_height_from_one_fixed_original_rim_using_its_exact_nonpure_frames
