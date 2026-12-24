import C30RTod6TheTrueMarkedOrdinaryMemberOfTheOneEndRosterGeneratesAllItsPhysicalMovingAngleBoundsForTheActualCofinalDeformationOnItsOwnHorizonExponential
import C30RTod6TheAttainedAndMissingCornerMembersOfOneActualRimRosterProduceTheirOwnSignedPhysicalAngularReceiversAndOneCofinalNormalBoundFromTheirOriginalClockAndEnteredEvents
import C30RTod6TheActualCountedPhysicalCapRosterWithPositiveGravityControlsItsEntireSolvedSharpFillingHeightFromOneFixedRimForAllParametersWithoutCaseDependentCausalOrAngularInputs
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
local instance c30rTod6RegisteredHeightOrbitChartGS {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualGSCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualGSCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin

/-- The positive end belongs to the given marked orbit quotient. A single Lorentz observer price is asserted for all its genuine measured centres on every late physical filling; its angular flow is the one on the original mark, including in a partly missing corner. The two true Gaussian normal units are reciprocal. -/
def C30RTod6OneRegisteredPositiveEndDeterminesItsOwnWholeAngularObserverBook
   [Fintype Ix] (Cidx:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
   (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(i:Ix)
   (D:PhysicalReferenceForOneOriginalMark R₀ i)(act:StationaryFlow ↥i.val)(speed κ:ℝ):Prop:=
   ∃(Z:Type uM)(top:TopologicalSpace Z), letI:=top
   ∃(mark:↥i.val≃ₜZ)(θ:Z→OpenPartialHomeomorph Z Ω)(Xw:Z→E→M)(near:Z→Set Z)(σ μ η:ℝ),
   σ=speed ∧ σ^2=1 ∧ 0<μ ∧ 0<η ∧ μ*η=1 ∧ (∀j,near j⊆(θ j).source) ∧
   (∀t x,(c30rTod6NativeFiniteClockPhase act speed σ).eval t x=D.P.eval t x) ∧
   ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
   C30RTod6OneWholePhysicalPositiveAngularBodyPaysTheActualSolvedCutObserver Cidx N Qe book.log (some i) mark θ Xw near
       (c30rTod6NativeFiniteClockPhase act speed σ) κ μ η B b₀ σ cuts

theorem c30rTod6_any_positive_gravity_member_of_the_original_chosen_physical_cap_roster_itself_generates_its_complete_marked_end_observer_on_every_actual_late_normalized_maximal_graph
    [Fintype Ix] (Cidx:Type*)
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D original U.charted U.time.t j₀)
    (sep:Pairwise (Disjoint on (fun j=>(book.log j).source)))
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=EndY) N₀ Qe i (book.log (some i)) l κ X phase (book.angle (some i))→
    C30RTod6OneRegisteredPositiveEndDeterminesItsOwnWholeAngularObserverBook R₀ Cidx N₀ Qe book i D phase.action phase.ang κ:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase physical cap
  have read (σ:ℝ)(sign:σ^2=1)(pa:phase.action=D.P)(sp:phase.ang=σ) (t:ℝ)(y:↥i.val):
      (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ).eval t y=D.P.eval t y:=by
    change phase.action.eval (phase.ang*(σ*t)) y=D.P.eval t y
    rw [pa,sp,←mul_assoc,←sq,sign,one_mul]
  rcases physical with ordinary|bothMixed
  · obtain ⟨up,T,u,V,nm,model,tp,per,_,_,branch⟩:=ordinary
    rcases branch with ⟨bad,_⟩|⟨_,_,_,pa,sp,_,zeroEq,_⟩
    · exact ((ne_of_gt kp) bad).elim
    let J₀:=fun(r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • nm w)
    let σ:=orientedStationaryTime up 1
    let μ:=Real.sqrt (κ/2)
    have mp:0<μ:=Real.sqrt_pos.mpr (by positivity)
    have ss:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
    have here(r:ℝ)(hr:l<r)(y:↥i.val):
        (N₀.product (0,(book.log (some i)).symm (r,y))).val=J₀ ((κ/2)*Real.exp (-r)^2) (-((2*r-Real.log (κ/2))/(2*κ)),y):=by
      rw [same]; exact (zero r hr y).trans (zeroEq.2.2.2.2 r y)
    obtain ⟨A,W,paid⟩:=c30rTod6_the_actual_normalized_ordinary_member_of_the_true_terminal_cap_roster_produces_its_own_entire_physical_moving_observer_bound_from_the_same_zero_clock_no_auxiliary_signed_receivers_required
        R₀ Cidx N₀ Qe qa qb qψ i book D up T κ tp kp u V nm model sep gap X phase l cap pa sp here
    exact ⟨↥i.val,inferInstance,Homeomorph.refl _,chartAt Ω,actualArmSpacetimeRead J₀ κ,fun p=>(W p).near,σ,μ,μ⁻¹,
       sp.symm,ss,mp,inv_pos.mpr mp,mul_inv_cancel₀ mp.ne',fun j=>(W j).chart,read σ ss pa sp,paid⟩
  · have mixed {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
         (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i))):
         C30RTod6OneRegisteredPositiveEndDeterminesItsOwnWholeAngularObserverBook R₀ Cidx N₀ Qe book i D phase.action phase.ang κ:=by
      obtain ⟨G₀,A,W,ev,paid⟩:=c30rTod6_both_kinds_of_real_mixed_member_of_the_solved_filling_generate_the_entire_angular_normal_estimate_from_the_same_chosen_original_receiving_field_and_its_marked_flow_without_a_given_signed_room
          R₀ Cidx adm N₀ Qe qa qb qψ i book U l late same sameCh mark D κ F original j₀ strong sep gap X phase h cap
      obtain ⟨_,_,_,_,_,_,_,_,pa,sp,_⟩:=h
      exact ⟨Z,inferInstance,mark,fun j=>(A j).θ,fun j=>(A j).X,fun j=>(W j).near,1,1,1,
         sp.symm,by norm_num,zero_lt_one,zero_lt_one,one_mul _,fun j=>(W j).chart,read 1 (by norm_num) pa sp,paid⟩
    rcases bothMixed with full|part
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_any_positive_gravity_member_of_the_original_chosen_physical_cap_roster_itself_generates_its_complete_marked_end_observer_on_every_actual_late_normalized_maximal_graph
