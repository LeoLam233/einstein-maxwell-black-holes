import C30RTod5EachLiteralChosenInnerCapReadsBothOfItsTrueDensitizedAngularCancellationsThroughoutItsWholeActualInstalledTerminalTargetR4
import C30RTod5ThePhysicalEvenHeightHasItsLiteralSmoothGermOnTheWholeActualTwoPageTerminalChartR3
import C30RTod5TheSamePureInnerCapPaysTheOriginalEvenBarrierGermAndBothCurvaturesInEveryActualSolverRoomR5

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
local notation "Ω"=>ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type*}[Finite I][Fintype (Option I)] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx"=>Option I
local notation "Ang"=>C30RTod5SharpRimAngle Y
local notation "Nov"=>C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw"=>(Σ j:Idx,Ang j)
local notation "Q"=>C30RBase H

set_option maxHeartbeats 0 in
/-- The entire pure signed part of the true old graph comparison
has its strict upper/lower physical curvature in any actual solver
room, including the joined sphere. Its four angular rows and
unrounded signed tangent are all read from this original filling. -/
theorem c30rTod5_each_actual_pure_point_of_the_original_old_filling_pays_the_two_true_native_barriers_of_its_own_fixed_profile
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    [ChartedSpace SpaceModel (OrbitSpace H.flow H.outside)]
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (c b:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    {φ:Idx→ℝ→ℝ}(X:C30RTod5SamePhysicalCutRadius B.log c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (P:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R ({(1:ℝ)}:Set ℝ))
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
    (old:Bool×Q)(terminal:Aw)(i:I)(y:Y i)(label:R.label ⟨some i,y⟩=some i)
    (modEq:W.model ⟨some i,y⟩=P.producesIntrinsicCaps.writtenModel ⟨some i,y⟩)
    (inner:P.kind (some i)≠.asymptoticallyFlat)(clock:P.timeUnits (some i)=1)
    (r₀:ℝ)(h q:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-r₀) r₀))
    (even:∀r∈Ioo (-r₀) r₀,h (-r)=h r)
    (R₀:Real.exp (-(b (some i)))<r₀)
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
    let D:=ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))
    let C:=A.closedWrittenDoubleCover.repackNative L
    let j:Aw:=⟨some i,y⟩
    let U:D→ℝ:=fun x=>h (Real.exp (-((B.log (some i)) x.val.2.val).1)-Real.exp (-(c (some i))))
    let S:=fun r=>c30rTod5PhysicalSignedEndRadius (P.scale (some i)) r
    (∀ r∈Ioo (-r₀) r₀,0<S r ∧
      (if P.kind (some i)=.nondegenerate then
        0<1-(P.κ (some i)*S r)^2*(deriv h r)^2 ∧
        (P.κ (some i)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (some i)*S r)^2*(deriv h r)^2)=q r
      else 0<1-(S r)^4*(deriv h r)^2 ∧
        (S r)^3*deriv h r/Real.sqrt (1-(S r)^4*(deriv h r)^2)=q r) ∧ deriv q r<0)→
    ∀(x:D),x∈R.physicalRoom (.cap j)→
    ∀(m:C30RTod5SignedFillIndex H Aw),x∈(C.chart m).source→
    let y:=C.chart m x
    let z:=actualAxisRepack.symm (0,y)
    let G:Cov2:=fun w=>(W.actualWholePhysicalFill old terminal).actualTensor 1 m (actualAxisRepack w).2
    let p (a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun x:D=>a*U x)∘(C.chart m).symm)
    (∃O:Set SpaceModel,IsOpen O ∧ y∈O ∧ ContDiffOn ℝ 2 (U∘(C.chart m).symm) O) ∧
    0<stationaryGraphPressure G (p 1) z ∧ 0<stationaryGraphPressure G (p (-1)) z ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p 1)) z<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p (-1))) z:=by
  letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
  letI(j:I):ChartedSpace Ω (Y j):=B.ch (some j)
  intro G K cancel fields install D C j U S rad x pure m xm
  have pEq:∀s,p j.1 s=P.gapUnits (R.label j)*(Real.exp (-s)-Real.exp (-(c j.1))):=by
    intro s
    rw [show R.label j=some i from label]
    exact radial s
  have A₀:=c30rTod5_the_whole_original_signed_terminal_chart_reads_its_own_even_barrier_height_through_the_join
    B.log c b p B.angle X L A dom rd j (P.gapUnits (R.label j)) r₀ (P.gapUnitsPos _) R₀ pS pEq h hC even
  have θ:=c30rTod5_the_same_native_terminal_angular_target_pays_both_actual_installed_cap_divergences_without_an_overlap_assumption
    B c p (X.radius∘Subtype.val) L A R P dom rd G K cancel fields install i y
  have ir:P.kind (R.label j)≠.asymptoticallyFlat:=label.symm ▸ inner
  have clk:P.timeUnits (R.label j)=1:=label.symm ▸ clock
  exact c30rTod5_the_true_even_height_at_a_genuine_cap_event_has_both_barrier_prices_in_the_actual_original_solver_room
    N Qe P W old terminal j modEq ir clk r₀ h q hC x pure m xm U A₀.1
    (by simpa only [show R.label j=some i from label] using rad) θ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_actual_pure_point_of_the_original_old_filling_pays_the_two_true_native_barriers_of_its_own_fixed_profile
