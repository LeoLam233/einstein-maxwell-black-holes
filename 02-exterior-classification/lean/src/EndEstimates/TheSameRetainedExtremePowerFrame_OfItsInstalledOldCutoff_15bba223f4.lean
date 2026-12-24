import C30RTod6TheGenuineRawClosedExtremeSwitchAndBothRealRetainedPagesOfTheSameChargedEndDeliverEveryPrescribedPowerFrameInTheirOwnSignedRoom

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
local instance c30rTod6ApprovedRetainedFrameNativeOriginalEnumerationOrbitChart
    {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R₀.sectionSet
private abbrev c30rTod6RetainedActualOriginalEnumerationCarrier (R:OriginalC30RSignedDegreeSection H) (i:edgeComponents R.sectionSet) := ↥i.val
local notation "EndY" => c30rTod6RetainedActualOriginalEnumerationCarrier R₀
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle EndY
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=Ix)
local notation "Aw" => Sigma Ang
private abbrev sameOriginalRetainedActualOptionEnum {I:Type*} [Fintype I] : Fintype (Option I) := inferInstance
/-- The finite sum in a physical cutoff is invariant under a change of the
enumeration.  For a general original index type this is propositional
transport, not definitional equality of the two sum operators. -/
private theorem physicalOriginalEnumerationEqualityForItsTrueCutoffSum {I:Type*}[Fintype I](f:Option I→ℝ) :
  let sm:=fun a:Fintype (Option I)=>letI:=a; Finset.univ.sum f
  sm (Fintype.ofFinite (Option I))=sm (sameOriginalRetainedActualOptionEnum (I:=I)):=by
  intro sm
  fail_if_success rfl
  exact congrArg sm (Subsingleton.elim _ _)

theorem c30rTod6_the_same_measured_retained_extreme_power_frame_uses_the_actual_enumeration_of_its_one_native_original_cutoff_without_a_new_filling
    [Fintype Ix][fo:Fintype Idx](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    (i:Ix)[CompactSpace ↥i.val](ref:PhysicalReferenceForOneOriginalMark R₀ i)(l exponent:ℝ)(pos:0<exponent)(lt:exponent<1)
    (man:letI:ChartedSpace Ω ↥i.val:=B.ch (some i); IsManifold PC ∞ ↥i.val):
    letI:=B.ch
    letI:ChartedSpace Ω ↥i.val:=B.ch (some i)
    letI:=man
    ∀(tre:↥i.val→ℝ×ℝ×ℝ)(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (head:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase (C:=↥i.val) N Qe (B.log (some i)) ref.P l)
      (phys:C30RTod6OneRealFixedAlphaHeadOwnsEverySubcriticalExtremePower N Qe R₀ i ref (B.log (some i)) l head X₀ tre),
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
        C30RTod6ActualExtremeNonpureEndPowerFrameAt exponent (X:=X) W old terminal (some i) s x:=by
  classical
  have eq:fo=sameOriginalRetainedActualOptionEnum (I:=Ix):=Subsingleton.elim _ _
  subst fo
  exact c30rTod6_the_one_actual_extreme_measurement_head_supplies_both_true_retained_pages_with_each_subcritical_native_power_frame R₀ N Qe B i ref l exponent pos lt man
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_measured_retained_extreme_power_frame_uses_the_actual_enumeration_of_its_one_native_original_cutoff_without_a_new_filling
