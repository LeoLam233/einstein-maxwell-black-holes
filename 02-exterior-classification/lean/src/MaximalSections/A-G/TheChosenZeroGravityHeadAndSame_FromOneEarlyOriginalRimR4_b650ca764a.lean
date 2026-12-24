import C30RTod5TheChosenZeroGravityHeadAndSameInstalledDoublePayItsWholeSolvedHeightFromOneEarlyOriginalRimFromItsTrueFramesR2
import C30RTod5TheSameMeasuredExtremeHeadPaysTheActualClosedPhysicalPowerFrameWithItsLiteralCapFieldsR6
import C30RTod5TheSameExtremeHeadPaysItsActualRetainedPowerFrameImmediatelyOnBothOriginalSheetsR2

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
local instance c30rTod5WholeExtremePowerHeightOrbitChart
    {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R₀.sectionSet
private abbrev c30rTod5WholeExtremePowerHeightCarrier (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := ↥i.val
local notation "EndY" => c30rTod5WholeExtremePowerHeightCarrier R₀
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=Ix)
local notation "Aw" => Sigma Ang
private abbrev c30rTod5DefaultOptionalFiniteRoster {I:Type*}[Fintype I]: Fintype (Option I):=inferInstance

set_option maxHeartbeats 0 in
/-- One early actual sphere of the same original extreme end controls the
height of every later physical sharp solution. The pure cap, the closed
shoulders and both unchanged pages obtain their own tests from the one
original Gaussian book, with no auxiliary curvature or angle hypotheses. -/
theorem c30rTod5_the_same_selected_zero_gravity_measurement_head_bounds_the_whole_true_solved_end_from_one_original_early_reference_rim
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
  have enumEq:rosterFinite=c30rTod5DefaultOptionalFiniteRoster (I:=Ix):=Subsingleton.elim _ _
  subst rosterFinite
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
  letI:IsManifold PC ∞ ↥i.val:=man
  intro G tre X₀ h phys G' orig atOne
  have fieldsOne(y:↥i.val):G'.Γ (some i) 1 y=X₀.Γ y ∧ G'.γ (some i) 1 y=X₀.γ y ∧
      G'.Yfield (some i) 1 y=X₀.Y y ∧ G'.Wfield (some i) 1 y=X₀.W y:=by
    obtain ⟨a,b,c,d⟩:=atOne y
    obtain ⟨e,f,g,h⟩:=orig y
    exact ⟨a.trans e,b.trans f,c.trans g,d.trans h⟩
  obtain ⟨η₀,δ₀,closed⟩:=
    c30rTod5_the_same_extreme_head_and_actual_installed_cap_pay_the_closed_nonpure_power_frame
      R₀ N Qe B i ref l man G tre X₀ h phys fieldsOne
  obtain ⟨η₁,δ₁,uncut⟩:=
    c30rTod5_the_same_true_extreme_head_gives_every_actual_retained_point_its_literal_power_frame_on_either_page
      R₀ N Qe B i ref l man (tre (some i)) X₀ h phys
  refine c30rTod5_the_same_true_installed_extreme_end_measures_every_solved_height_from_one_fixed_original_rim_using_its_exact_nonpure_frames
    R₀ N Qe B C₀ room depth sep i ref l bMin man G tre X₀ h phys orig atOne (min η₀ η₁) (lt_min δ₀ δ₁) ?_
  intro c p φ X L A R band P W one dom rd label shape installed kind time scale lo hi fields s sb sc old terminal K d F
  constructor
  · intro x a q room low high small
    exact closed c p φ X L A R band P W one dom rd label shape installed kind time scale lo hi fields
      s sb sc old terminal x a q room low high (small.trans_le (min_le_left _ _))
  · intro x room side deep small
    exact uncut c φ X L A R band W s sb sc old terminal x room side deep (small.trans_le (min_le_right _ _))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_zero_gravity_measurement_head_bounds_the_whole_true_solved_end_from_one_original_early_reference_rim
