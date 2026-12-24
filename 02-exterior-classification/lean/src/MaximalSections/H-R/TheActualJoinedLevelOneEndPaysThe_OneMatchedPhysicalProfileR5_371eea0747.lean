import C30RTod5TheSamePhysicalOldInnerBarrierIsPaidOnItsWholeOriginalJoinedEndUsingItsOwnClosedSwitchAndUnchangedPowerCurvaturesR3
import C30RTod5BothStrictPhysicalSignsOnTheOriginalSignedDoubleGiveTheExactUniformEndHeightOfTheSameSolvedOldMaximalGraphR3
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
/-- For one literal installed cap and one literal original old
solution, the already measured closed transition and retained
neck meet the same rounded pure models at both numerical joins.
The resulting bound belongs to the very same normalized old
height on both sheets and takes its initial value only on the
actual fixed reference sphere, not on the artificial cap seam. -/
theorem c30rTod5_the_same_actual_old_height_is_bounded_by_its_literal_rounded_profile_on_the_entire_joined_end_once_the_one_true_reference_rim_has_been_bounded
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    [ChartedSpace SpaceModel (OrbitSpace H.flow H.outside)]
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (book:ActualGraphNativeLogClockCollars Q Idx)
    (rooms:∀j,(book.room j:Set Q)=(B.log j).source)(depths:∀j,book.depth j=fun q=>(B.log j q).1)
    (sep:Pairwise (Disjoint on (fun j=>(B.log j).source)))
    (c b:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (P:C30RTod5OriginalAngularCapSeed R S₁)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
    (side:∀j,R.side j=Subtype.val ⁻¹' (B.log j).source)(tag:R.label=Sigma.fst)
    (same:∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)
    (old:Bool×Q)(terminal:Aw)(i:I)(fixedDepth:ℝ)
    (bLo:book.start (some i)≤fixedDepth)(bHi:fixedDepth<c (some i))
    (inner:P.kind (some i)≠.asymptoticallyFlat)(clock:P.timeUnits (some i)=1)
    (R₀ B₀:ℝ)(h q bound:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-R₀) R₀))
    (even:∀r∈Ioo (-R₀) R₀,h (-r)=h r)
    (small:Real.exp (-(b (some i)))<R₀)(rref:Real.exp (-fixedDepth)<R₀)
    (level:h (Real.exp (-fixedDepth)-Real.exp (-(c (some i))))=B₀)
    (estimate:∀r∈Icc (Real.exp (-(c (some i)))) (Real.exp (-fixedDepth)),h (r-Real.exp (-(c (some i))))≤bound r)
    (pS:(p (some i)).source=Ioi (b (some i)))
    (pφ:∀s,p (some i) s=φ (some i) s)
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
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let S:=fun r=>c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r
    let signAt:=fun x (j:C30RTod5SignedFillIndex H Aw)=>
      OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (B.log (some i)) h (Real.exp (-(c (some i)))) x j
    let Qread:=fun x:D=>x.val.2.val
    let D₀:Set D:={x:D|Qread x∈(B.log (some i)).source ∧ fixedDepth≤(B.log (some i) (Qread x)).1}
    (∀ r∈Ioo (-R₀) R₀,0<S r ∧
      (if P.kind (some i)=.nondegenerate then
        0<1-(P.κ (some i)*S r)^2*(deriv h r)^2 ∧
        (P.κ (some i)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (some i)*S r)^2*(deriv h r)^2)=q r
      else 0<1-(S r)^4*(deriv h r)^2 ∧
        (S r)^3*deriv h r/Real.sqrt (1-(S r)^4*(deriv h r)^2)=q r) ∧ deriv q r<0)→
    (∀(x:D),x.val.2∈R.side (some i)→fixedDepth≤(B.log (some i) (Qread x)).1→
      R.lo (some i)≤d x.val.2→∀j,x∈(C.chart j).source→signAt x j)→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:BoundedContinuousFunction D ℝ),
    C30RTod5ActualNormalizedSharpZero F base 1 u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H Aw),
    (∀x,A'.chart x=C.chart (j x))→(∀x z,F.G 1 x z=Z.actualTensor 1 (j x) z)→
    (∀x∈D₀,(B.log (some i) (Qread x)).1=fixedDepth→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤h (Real.exp (-((B.log (some i)) (Qread x)).1)-Real.exp (-(c (some i)))) ∧
      |u x|≤bound (Real.exp (-((B.log (some i)) (Qread x)).1)):=by
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
  intro G K cancel innerAngles seed d D C Z S signAt Qread D₀ flux nonPure A' F base u zero Inv j frame fields height
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  have whole:∀x:D,Qread x∈(B.log (some i)).source→fixedDepth≤(B.log (some i) (Qread x)).1→
      ∀j,x∈(C.chart j).source→signAt x j:=
    c30rTod5_the_same_old_even_inner_profile_has_both_true_signs_at_every_joined_physical_end_point_including_all_joins
      N Qe B c b p φ X L A R P W dom rd side tag same old terminal i fixedDepth inner clock
      R₀ h q hC even small pS radial G K cancel innerAngles seed flux
      (fun x xs dp _ _ _ _ lo _ j src=>nonPure x xs dp lo j src)
      (fun x xs dp hi j src=>nonPure x xs dp ((R.loLtHi (some i)).trans hi).le j src)
  have radialφ:∀s,φ (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))):=
    fun s=>(pφ s).symm.trans (radial s)
  exact c30rTod5_the_fixed_actual_signed_solver_and_its_own_capped_end_get_the_same_entire_two_sided_comparison_height_from_one_true_reference_rim
    N Qe book B.log rooms depths sep c φ X A L R W old terminal (some i) fixedDepth bLo bHi
    (P.gapUnits (some i)) (P.gapUnitsPos (some i)) radialφ h R₀ B₀ rref hC even level bound estimate
    A' F base u zero Inv j frame fields height
    (by
      intro x hx
      have X:=interior_subset hx
      have xs:x∈(C.chart (j x)).source:=frame x ▸ A'.memSource x
      exact whole x X.1 X.2 (j x) xs)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_old_height_is_bounded_by_its_literal_rounded_profile_on_the_entire_joined_end_once_the_one_true_reference_rim_has_been_bounded
