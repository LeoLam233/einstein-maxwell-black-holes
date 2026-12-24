import C30RTod5TheActuallyInstalledPureInnerEndInTheSameBareOldFillingPaysBothStrictPowerBarriersInItsOwnSolverChartR2
import C30RTod5TheTrueOldInnerComparisonUsesItsActualPureClosedActiveAndStrictUnmodifiedRoomsAndTheSameEvenPowerProfileWithoutLosingTheirSeamsR2
import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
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

set_option maxHeartbeats 0 in
/-- With the two true material power estimates on the unrounded
portion of one fixed old end, the actual angular cap supplies the
remaining rounded portion. The two numerical joining radii enter
the closed switch, so there is no extra physical boundary or
sign premise. The conclusion uses exactly the same old height,
physical tensor and whatever old solver chart is truly present. -/
theorem c30rTod5_the_same_old_even_inner_profile_has_both_true_signs_at_every_joined_physical_end_point_including_all_joins
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    [ChartedSpace SpaceModel (OrbitSpace H.flow H.outside)]
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (c b:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (P:C30RTod5OriginalAngularCapSeed R S₁)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
    (side:∀i,R.side i=Subtype.val ⁻¹' (B.log i).source)(tag:R.label=Sigma.fst)
    (same:∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)
    (old:Bool×Q)(terminal:Aw)(i:I)(fixedDepth:ℝ)
    (inner:P.kind (some i)≠.asymptoticallyFlat)(clock:P.timeUnits (some i)=1)
    (R₀:ℝ)(h q:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-R₀) R₀))
    (even:∀r∈Ioo (-R₀) R₀,h (-r)=h r)
    (r₀:Real.exp (-(b (some i)))<R₀)
    (pS:(p (some i)).source=Ioi (b (some i)))
    (radial:∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i))))):
    letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
    letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (K:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i)),
      (∀i:I,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (K i))→
      (∀i:I,∀s y,G.Γ (some i) s y=(K i).Γ y ∧ G.γ (some i) s y=(K i).γ y ∧
        G.Yfield (some i) s y=(K i).Y y ∧ G.Wfield (some i) s y=(K i).W y)→
      (∀j z,P.Γ j z=G.capGamma B.angle j z ∧ P.γ j z=G.capScreen B.angle j z ∧
        P.Y j z=G.capY B.angle j z ∧ P.W j z=G.capW B.angle j z)→
    let d:=X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let S:=fun r=>c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r
    let signAt:=fun x (j:C30RTod5SignedFillIndex H Aw)=>
      OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (B.log (some i)) h (Real.exp (-(c (some i)))) x j
    (∀ r∈Ioo (-R₀) R₀,0<S r ∧
      (if P.kind (some i)=.nondegenerate then
        0<1-(P.κ (some i)*S r)^2*(deriv h r)^2 ∧
        (P.κ (some i)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (some i)*S r)^2*(deriv h r)^2)=q r
      else 0<1-(S r)^4*(deriv h r)^2 ∧
        (S r)^3*deriv h r/Real.sqrt (1-(S r)^4*(deriv h r)^2)=q r) ∧ deriv q r<0)→
    (∀(x:D),x.val.2∈R.side (some i)→fixedDepth≤(B.log (some i) x.val.2.val).1→∀k a,R.label k=some i→x∈R.physicalRoom (.switch k a)→
      R.lo (some i)≤d x.val.2→d x.val.2≤R.hi (some i)→
      ∀j,x∈(C.chart j).source→signAt x j)→
    (∀(x:D),x.val.2∈R.side (some i)→fixedDepth≤(B.log (some i) x.val.2.val).1→R.hi (some i)<d x.val.2→
      ∀j,x∈(C.chart j).source→signAt x j)→
    ∀(x:D),x.val.2.val∈(B.log (some i)).source→fixedDepth≤(B.log (some i) x.val.2.val).1→
      ∀j,x∈(C.chart j).source→signAt x j:=by
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
  intro G K cancel fields install d D C S signAt flux active retained x xE late j xj
  have xi:x.val.2∈R.side (some i):=by rw [side];exact xE
  obtain ⟨low,band,_⟩:=c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster R (some i) x xi
  by_cases inn:d x.val.2<R.lo (some i)
  · obtain ⟨⟨k,y⟩,tag₀,hit⟩:=low inn
    have eq:k=some i:=by rw [tag] at tag₀;exact tag₀
    subst k
    exact c30rTod5_each_actual_pure_point_of_the_original_old_filling_pays_the_two_true_native_barriers_of_its_own_fixed_profile
      N Qe B c b p X L A R P W dom rd old terminal i y (by rw [tag]) (same ⟨some i,y⟩)
      inner clock R₀ h q hC even r₀ pS radial G K cancel fields install flux x hit j xj
  · by_cases med:d x.val.2≤R.hi (some i)
    · obtain ⟨k,a,eq,X⟩:=band (le_of_not_gt inn) med
      exact active x xi late k a eq X (le_of_not_gt inn) med j xj
    · exact retained x xi late (lt_of_not_ge med) j xj

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_even_inner_profile_has_both_true_signs_at_every_joined_physical_end_point_including_all_joins
