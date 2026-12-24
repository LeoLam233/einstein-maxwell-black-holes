import C30RTod5TheSameCountedExtremeComparisonHeadAlsoPaysItsActualClosedAndRetainedPowerCoversAndItsTrueAngularDensitiesR2
import C30RTod5TheActualStrictlyRetainedExtremePointPaysTheSamePhysicalPowerFrameAtEveryCanonicalParameterOnBothOriginalPagesR2
import C30RTod5TheSameTwoPhysicalExtremeShouldersAndBothStrictlyRetainedPagesSupplyTheWholeSolvedHeightOnOneOriginalFixedRimR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds WedgeEdge
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.RestHarmonic
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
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
local instance c30rTod5ActualRetainedExtremePowerFrameOrbitChart
    {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R₀.sectionSet
private abbrev c30rTod5ActualRetainedExtremePowerFrameCarrier (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := ↥i.val
local notation "EndY" => c30rTod5ActualRetainedExtremePowerFrameCarrier R₀
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=Ix)
local notation "Aw" => Sigma Ang

set_option maxHeartbeats 0 in
/-- The retained frame comes from the uncut measured Gaussian and the
literal positive or negative page of this very filling. -/
theorem c30rTod5_the_same_true_extreme_head_gives_every_actual_retained_point_its_literal_power_frame_on_either_page
    [Fintype Ix](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    (i:Ix)[CompactSpace ↥i.val](ref:PhysicalReferenceForOneOriginalMark R₀ i)(l:ℝ)
    (man:letI:ChartedSpace Ω ↥i.val:=B.ch (some i); IsManifold PC ∞ ↥i.val):
    letI:=B.ch
    letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
    letI:=man
    ∀(tre:↥i.val→ℝ×ℝ×ℝ)(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=↥i.val) N Qe (B.log (some i)) ref.P l)
      (phys:C30RTod5SameFixedAlphaHeadOwnsItsExtremePowerGeometry N Qe R₀ i ref (B.log (some i)) l head X₀ tre),
    ∃η>0,∀(c:Idx→ℝ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (s:ℝ),s∈band→s∈Icc (0:ℝ) 1→∀(old:Bool×Q)(terminal:Aw),
      let K:=c30rTod5SameOriginalCut B.log c
      let d:=X.radius∘(Subtype.val:K→Q)
      let F:=ActualFillingDouble d
      ∀x:F,x.val.2.val∈(B.log (some i)).source→x.val.2∈R.side (some i)→
        R.hi (some i)<d x.val.2→Real.exp (-((B.log (some i)) x.val.2.val).1)<η→
        C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal (some i) s x:=by
  classical
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
  letI:IsManifold PC ∞ ↥i.val:=man
  intro tre X₀ h phys
  let σ:=orientedStationaryTime h.up 1
  have si:σ^2=1:=by cases e:h.up <;> norm_num [σ,e,orientedStationaryTime]
  have gp(y:↥i.val):0<h.Γ y:=(h.boundΓ y).1
  let log:OpenPartialHomeomorph Q (ℝ×↥i.val):=B.log (some i)
  have logS:ContMDiffOn (RModel.prod PC) CutModel ∞ log.symm log.target:=B.invSmooth (some i)
  obtain ⟨δ,δp,uncut⟩:=
    c30rTod5_the_same_genuine_unchanged_extreme_point_on_either_original_filled_page_pays_its_unscaled_power_frame_from_its_own_retained_cover_alone
      (H:=H) τ Qe R₀ i (ch₀:=B.ch (some i)) (man₀:=man) h.J h.Γ h.Φ ref.P h.up phys.A tre (1/2) 1 l h.η h.ηp phys.Γsmooth.continuous gp N B.log B.angle
        σ si h.invP h.invΦ h.commute h.flight h.event h.rS.continuous h.rS logS phys.retained
  refine ⟨δ,δp,?_⟩
  intro c φ X L A R band W s sb sc old terminal K d F₀ x xe xs xa small
  obtain ⟨⟨page,k⟩,read⟩:=x.property
  have point:actualFillingDoubleIncl d page k=x:=Subtype.ext read
  have site:k=x.val.2:=congrArg Prod.snd read
  have ke:k.val∈(B.log (some i)).source:=by rw [site];exact xe
  have ks:k∈R.side (some i):=by rw [site];exact xs
  have ka:R.hi (some i)<X.radius k.val:=by rw [site];exact xa
  have sm:Real.exp (-((B.log (some i)) k.val).1)<δ:=by rw [site];exact small
  obtain ⟨G,f,z,r,m,rp,mp,zp,sg,rad,src,cent,det,smo,tim,paid⟩:=
    uncut K X.radius L A R W old terminal k page ke ks ka sm
  have val:=paid s sb sc
  have frame:C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal (some i) s (actualFillingDoubleIncl d page k):=
    ⟨.inl (page,k.val),G s,f,z,r,σ,m,rp,mp,zp,sg,rad,src,cent,det,smo,val.1,tim,val.2⟩
  exact (congrArg (fun q:F₀=>C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal (some i) s q) point).mp frame

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_extreme_head_gives_every_actual_retained_point_its_literal_power_frame_on_either_page
