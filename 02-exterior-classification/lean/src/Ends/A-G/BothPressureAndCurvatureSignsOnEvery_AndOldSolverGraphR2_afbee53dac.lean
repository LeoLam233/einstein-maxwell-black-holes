import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Finite I][Fintype (Option I)] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)


/-- Tested on the old parameter 1. All material and terminal chart inputs
are literal installation data of the specified physical cut and cap.
There is no Euclidean room, open rechart, or assumed curvature price
in this predicate. The cutoff width is uniform before choosing the cut. -/
local instance c30rActualOrbitForOldPowerBook : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace

def EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(i:I)(κ slope power:ℝ)(extreme:Bool):
 letI:ChartedSpace Ω (Y i):=B.ch (some i)
 C30RTod5FixedNativePhysicalTerminalCapAngles (Y i)→Prop:=
 letI:ChartedSpace Ω (Y i):=B.ch (some i)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 fun X=>
 ∃δ>0,∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ){φ:Idx→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
 (native:∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(tag:R.label=Sigma.fst)
 (P:C30RTod5OriginalAngularCapSeed R S₁)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
 (installed:∀q,W.model q=P.producesIntrinsicCaps.writtenModel q)
 (scale:P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i)))
 (kind:P.kind (some i)=if extreme then .degenerate else .nondegenerate)
 (grav:P.κ (some i)=κ)(clock:P.timeUnits (some i)=1)
 (radial:∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))
 (lo:R.lo (some i)=P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (hi:R.hi (some i)=3*P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (fields:∀k y:Y i,let j:Aw:=⟨some i,k⟩;let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) k;y∈e.source→
    P.Γ j (1,e y)=X.Γ y ∧
    P.γ j (1,e y)=(X.γ y).bilinearComp (mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e.symm (e y)) (mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e.symm (e y)) ∧
    P.Y j (1,e y)=mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e y (X.Y y) ∧
    P.W j (1,e y)=mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e y (X.W y))
 (old:Bool×Q)(terminal:Aw)(k:Y i)(home:Bool×Q)
 (point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)))
 (live:point∈R.physicalRoom (.switch ⟨some i,k⟩ home))
 (low:R.lo (some i)≤D.radius point.val.2.val)(high:D.radius point.val.2.val≤R.hi (some i))
 (small:c30rTod5OriginalRatioScale false (c (some i))<δ)
 (h:ℝ→ℝ)(ρ lowH highH offset:ℝ)
 (atHeight:Real.exp (-((B.log (some i)) point.val.2.val).1)-ρ∈Ioo lowH highH)
 (hs:ContDiffAt ℝ 2 h (Real.exp (-((B.log (some i)) point.val.2.val).1)-ρ))
 (same:EqOn h (fun y=>offset+(if extreme then slope else -slope)*(ρ+y)^(if extreme then -power else power)) (Ioo lowH highH))
 (j:C30RTod5SignedFillIndex H Aw),
 point∈((A.closedWrittenDoubleCover.repackNative L).chart j).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (B.log (some i)) h ρ point j

end
end EMClassification.Tod4
