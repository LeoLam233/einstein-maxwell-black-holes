import C30RTod6AllThreeGenuinePhysicalPositiveGravityEndTypesRegisterEveryMovingAngularPointOfTheirActualLateMaximalDeformationsWithOneBoundAndOneCommonCutoff
import C30RTod6TheTwoActualMarkedMixedPositiveCapsPayTheFullHeightOfTheSameClosedParameterFillingAcrossBothPhysicalPagesItsTwoInstalledShouldersAndPureCapUsingOnlyItsRealFixedReferenceRim
import C30RSeatEndsEitherGenuineMixedClockOwnsTheSignedSharpMetricAndOneStationarySmoothTripleOfADMTracesOnAnyOfItsAlreadySelectedActualRindlerReceiversR2
import C30RTod6OneActualUnitClockRosterConstructsItsCofinalSharpParameterFillingsAndPaysEveryPhysicalPositiveEndHeightOnThoseVerySameCapsAndErnstTraces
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
local instance c30rTod6RegisteredHeightOrbitChartGQ {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualGQCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualGQCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)

private theorem c30rTod6_angular_period_of_the_actual_enriched_packet
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)(D:PhysicalReferenceForOneOriginalMark R₀ i)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(ch:ChartedSpace Ω ↥i.val)(time:M→ℝ)(z:ℝ→↥i.val→M)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D e ch time z):
    ∃T>0,∀y,D.P.eval T y=y:=by
  rcases strong with ordinary|mixed
  · obtain ⟨up,_,T,Tp,per,ch₀,_,κ,u,Vg,n,model,_⟩:=ordinary
    have pair:∀y:↥i.val,D.P.eval (orientedStationaryTime up T) y=y:=by
      intro y
      apply Subtype.ext
      have t:orientedStationaryTime up (orientedStationaryTime up T)=T:=by cases up <;> simp [orientedStationaryTime]
      exact ((model.2.2.1 (orientedStationaryTime up T) y).trans (congrArg (fun x=>F x y.val) t)).trans (per y.val y.property)
    refine ⟨T,Tp,?_⟩
    cases up
    · intro y
      have neg:D.P.eval (-T) y=y:=by simpa [orientedStationaryTime] using pair y
      calc
        D.P.eval T y=D.P.eval T (D.P.eval (-T) y):=congrArg (D.P.eval T) neg.symm
        _=D.P.eval (T+ -T) y:=(D.P.add _ _ _).symm
        _=y:=by rw [add_neg_cancel,D.P.zero]
    · simpa [orientedStationaryTime] using pair
  · obtain ⟨_,_,_,_,_,_,_,_,_,kind⟩:=mixed
    rcases kind with h|h
    · obtain ⟨_,_,_,packet⟩:=h
      obtain ⟨_,_,_,_,T,_,_,_,_,_,_,tp,_,_,_,per,_⟩:=packet
      exact ⟨T,tp,per⟩
    · obtain ⟨_,_,packet⟩:=h
      obtain ⟨_,_,_,_,T,_,_,_,_,_,_,tp,_,_,_,per,_⟩:=packet
      exact ⟨T,tp,per⟩

/-- The same marked end and positive wedge produce the raw and signed receivers, their genuine flow and time origins and the entire angular moving-solution estimate.  In the partially attained case nothing here assigns an event at the missing zero section. -/
theorem c30rTod6_both_kinds_of_real_mixed_member_of_the_solved_filling_generate_the_entire_angular_normal_estimate_from_the_same_chosen_original_receiving_field_and_its_marked_flow_without_a_given_signed_room [Fintype Ix] (Cidx:Type*)
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (i:Ix)[CompactSpace ↥i.val](book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    {old₀:ActualGraphNativeLogClockCollars Q Idx}
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old₀ (some i))(l:ℝ)(late:U.cut≤l)
    (same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    {Z:Type*}[TopologicalSpace Z](mark:↥i.val≃ₜZ)(D₀:PhysicalReferenceForOneOriginalMark R₀ i)(κ:ℝ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(raw:OpenPartialHomeomorph Q (ℝ×↥i.val))(z:ℝ→↥i.val→M)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D₀ raw U.charted U.time.t z)
    (sep:Pairwise (Disjoint on (fun j=>(book.log j).source)))
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
      OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D₀ κ X phase (book.angle (some i))→
      C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=EndY) N₀ Qe i (book.log (some i)) l κ X phase (book.angle (some i))→
      ∃(J₀:Ω×Z→M)(A:∀c:Z,OriginalCountedPhysicalRindlerPatch H J₀ κ c)(W:∀c:Z,OriginalCountedSignedSharpRindlerRoom Qe N₀ (A c)),
       (∀s>l,∀y,(N₀.product (0,(book.log (some i)).symm (s,y))).val=J₀ ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
       ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
       C30RTod6OneWholePhysicalPositiveAngularBodyPaysTheActualSolvedCutObserver Cidx N₀ Qe book.log (some i) mark (fun c=>(A c).θ) (fun c=>(A c).X) (fun c=>(W c).near) (c30rTod6NativeFiniteClockPhase phase.action phase.ang 1) κ 1 1 B b₀ 1 cuts:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase full cap
  obtain ⟨η,G₀,A₀,kp,ep,finite,event,move,phaseAct,phaseSign,dr,Γone,ar,sc,hm,data⟩:=
    c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D₀ κ X phase (book.angle (some i)) full
  letI:IsManifold PC ∞ ↥i.val:=hm
  letI:IsManifold PC ∞ (Ang (some i)):=hm
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  letI:CompactSpace Z:=⟨by simpa only [mark.surjective.range_eq] using isCompact_range mark.continuous⟩
  let A:=fun c:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A₀ c)
  obtain ⟨T,tp,per⟩:=c30rTod6_angular_period_of_the_actual_enriched_packet R₀ adm Qe F i D₀ raw U.charted U.time.t z strong
  have pc:Continuous (fun z:ℝ×↥i.val=>D₀.P.eval z.1 z.2):=by rw [←phaseAct];exact phase.smooth.continuous
  obtain ⟨W,_,_,_⟩:=the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits adm N₀ Qe qa qb qψ U l late mark D₀.P pc G₀ κ T η kp tp ep per (fun p hp s hs=>move s p hp hs) event A
  have kinv(c:Z):let k:=mark.toOpenPartialHomeomorph.trans (A c).θ;ContMDiffOn PC PC ∞ k.symm k.target:=by
    have us:=U.smooth
    rw [sameCh] at us
    have f:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N₀ U.chart U.low l (U.deep.le.trans late) U.target us mark (A₀ c) event
    exact f.2.2.1
  have flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G₀ ((r,r),mark y))=G₀ ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (D₀.P.eval t y)):=by
    intro r hr t y inside
    have rr:((r,r):Ω)∈truePositiveNormalSquare η:=by simp [truePositiveNormalSquare,hr.1,hr.2]
    have mv:clockedOriginalNormalMove κ t (r,r)∈truePositiveNormalSquare η:=by simpa only [clockedOriginalNormalMove,mul_comm r,neg_mul] using inside
    simpa only [clockedOriginalNormalMove,mul_comm r,neg_mul] using move t (r,r) rr mv y
  have event':∀s>l,∀y,(N₀.product (0,(book.log (some i)).symm (s,y))).val=G₀ ((Real.exp (-s),Real.exp (-s)),mark y):=by rw [same];exact event
  refine ⟨G₀,A,W,event',?_⟩
  intro B b₀ bp cuts grows
  exact c30rTod6_both_actual_marked_mixed_positive_end_types_pay_the_uniform_moving_physical_tilt_of_their_true_solved_filling_over_the_entire_marked_angular_carrier
    (Y:=Ang) (J:=Cidx) N₀ Qe book.log book.base book.target sep (some i) l κ kp X phase cap.1 gap (book.invSmooth (some i)) mark G₀ η D₀.P ep phaseAct phaseSign flight event' A W kinv B b₀ bp cuts grows
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_both_kinds_of_real_mixed_member_of_the_solved_filling_generate_the_entire_angular_normal_estimate_from_the_same_chosen_original_receiving_field_and_its_marked_flow_without_a_given_signed_room
