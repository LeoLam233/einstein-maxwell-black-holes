import C30RTod6TheTrueFiniteAngularCoverOfEveryOrdinaryAndMixedEndRetainsItsSameOpenPhysicalFlightTwoSpacetimeTimeSignsAndOriginalGraphForEachLateRoot
import C30RTod6EveryActualPositiveMemberOfTheOriginalSelectedCapRosterOwnsItsEntirePhysicalAngularObserverBoundOnEveryLaterSolvedSharpGraphWithoutSeparateBranchOrNormalInputs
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
local instance c30rTod6NativeClockOrbitChartJJGP {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualJJGPCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualJJGPCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)

/-- Within the original heterogeneous end roster, the ordinary branch produces the receiving atlas and physical reflection rooms from the same actual horizon exponential, before choosing any height/scale, angular centre, cut sequence or compact maximal solution. -/
theorem c30rTod6_the_registered_ordinary_physical_cap_installs_its_native_flight_and_actual_central_material_reader_for_the_whole_late_double [Fintype Ix] (Cidx:Type*)
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    {F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet}(i:Ix)[CompactSpace ↥i.val]
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(D₀:PhysicalReferenceForOneOriginalMark R₀ i)
    (up:Bool)(T κ:ℝ)(tp:0<T)(kp:0<κ)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(nm:(z:ℝ×↥i.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R₀ F i up T (book.ch (some i)) D₀.P u V nm κ)
    (sep:Pairwise (Disjoint on (fun j=>(book.log j).source)))
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    let J₀:=fun(r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • nm w)
    let σ:=orientedStationaryTime up 1
    let μ:=Real.sqrt (κ/2)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X)(l:ℝ),
     C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=EndY) N₀ Qe i (book.log (some i)) l κ X phase (book.angle (some i))→
     phase.action=D₀.P→phase.ang=σ→
     (∀r>l,∀y,(N₀.product (0,(book.log (some i)).symm (r,y))).val=J₀ ((κ/2)*Real.exp (-r)^2) (-((2*r-Real.log (κ/2))/(2*κ)),y))→
     ∃A:∀k:↥i.val,ActualNativeGaussianFermiWriter H J₀ κ T k,∃W:∀k:↥i.val,OriginalCountedSignedSharpOrdinaryRoom Qe N₀ (A k),
       ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
       C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover Cidx N₀ Qe book.log (some i) (Homeomorph.refl ↥i.val) (chartAt Ω) (actualArmSpacetimeRead J₀ κ) (fun k=>(W k).near) (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ) κ μ μ⁻¹ B b₀ σ cuts:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  intro J₀ σ μ X phase l cap pa ps event
  have full:=a_genuinely_normalized_ordinary_positive_gravity_end_supplies_a_single_signed_reflection_room_of_its_true_maximal_graph_ambient_Ernst_family_in_each_of_its_original_angular_coordinates N₀ Qe qa qb qψ R₀ i up T tp D₀ (book.ch (some i)) u V nm κ kp model
  choose A W hW using full
  have m:=model
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ep,move⟩:=m
  have sign:σ^2=1:=by cases up <;>norm_num [σ,orientedStationaryTime]
  have flight(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(v:ℝ×↥i.val)(t:ℝ):
    H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,D₀.P.eval (σ*t) v.2):=by
    have atR:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩
    have id:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
    exact (congrArg (fun t₁=>H.flow.eval t₁ (J₀ r v)) id.symm).trans (((move r atR v).2.1 (σ*t)).symm)
  refine ⟨A,W,?_⟩
  intro B b₀ bp cuts grows
  exact c30rTod6_the_ordinary_positive_gaussian_roster_feeds_the_literal_finite_window_and_its_actual_native_clock_to_each_solved_spacetime_normal
    (Y:=Ang) (J:=Cidx) N₀ Qe book.log book.base book.target sep (some i) l κ kp X phase cap.1 gap (book.invSmooth (some i))
    J₀ T η σ D₀.P ep sign pa ps flight event A W B b₀ bp cuts grows
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_registered_ordinary_physical_cap_installs_its_native_flight_and_actual_central_material_reader_for_the_whole_late_double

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
local instance c30rTod6NativeClockOrbitChartJJGQ {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualJJGQCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualJJGQCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)

private theorem c30rTod6_angular_period_for_the_actual_JJ_enriched_packet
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
theorem c30rTod6_the_registered_mixed_positive_physical_caps_install_their_literal_native_flights_and_actual_central_material_readers_for_the_whole_late_double [Fintype Ix] (Cidx:Type*)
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
       C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover Cidx N₀ Qe book.log (some i) mark (fun c=>(A c).θ) (fun c=>(A c).X) (fun c=>(W c).near) (c30rTod6NativeFiniteClockPhase phase.action phase.ang 1) κ 1 1 B b₀ 1 cuts:=by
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
  obtain ⟨T,tp,per⟩:=c30rTod6_angular_period_for_the_actual_JJ_enriched_packet R₀ adm Qe F i D₀ raw U.charted U.time.t z strong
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
  exact c30rTod6_the_true_original_marked_mixed_positive_ends_supply_the_same_spacetime_flight_and_actual_normal_comparison_on_every_late_physical_angular_page
    (Y:=Ang) (J:=Cidx) N₀ Qe book.log book.base book.target sep (some i) l κ kp X phase cap.1 gap (book.invSmooth (some i)) mark G₀ η D₀.P ep phaseAct phaseSign flight event' A W kinv B b₀ bp cuts grows
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_registered_mixed_positive_physical_caps_install_their_literal_native_flights_and_actual_central_material_readers_for_the_whole_late_double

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
local instance c30rTod6NativeClockOrbitChartJJGS {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualJJGSCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualJJGSCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin

/-- The positive end belongs to the given marked orbit quotient. A single Lorentz observer price is asserted for all its genuine measured centres on every late physical filling; its angular flow is the one on the original mark, including in a partly missing corner. The two true Gaussian normal units are reciprocal. -/
def C30RTod6TheActualSelectedPositiveEndHasTheSameRegisteredNativeAngularReaderForAllItsLateMeasuredRoots
   [Fintype Ix] (Cidx:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
   (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(i:Ix)
   (D:PhysicalReferenceForOneOriginalMark R₀ i)(act:StationaryFlow ↥i.val)(speed κ:ℝ):Prop:=
   ∃(Z:Type uM)(top:TopologicalSpace Z), letI:=top
   ∃(mark:↥i.val≃ₜZ)(θ:Z→OpenPartialHomeomorph Z Ω)(Xw:Z→E→M)(near:Z→Set Z)(σ μ η:ℝ),
   σ=speed ∧ σ^2=1 ∧ 0<μ ∧ 0<η ∧ μ*η=1 ∧ (∀j,near j⊆(θ j).source) ∧
   (∀t x,(c30rTod6NativeFiniteClockPhase act speed σ).eval t x=D.P.eval t x) ∧
   ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
   C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover Cidx N Qe book.log (some i) mark θ Xw near
       (c30rTod6NativeFiniteClockPhase act speed σ) κ μ η B b₀ σ cuts

theorem c30rTod6_every_registered_positive_gravity_end_of_the_actual_physical_cap_roster_gives_its_own_native_regular_page_and_genuine_material_time_observer_on_the_original_filling_root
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
    C30RTod6TheActualSelectedPositiveEndHasTheSameRegisteredNativeAngularReaderForAllItsLateMeasuredRoots R₀ Cidx N₀ Qe book i D phase.action phase.ang κ:=by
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
    obtain ⟨A,W,paid⟩:=c30rTod6_the_registered_ordinary_physical_cap_installs_its_native_flight_and_actual_central_material_reader_for_the_whole_late_double
        R₀ Cidx N₀ Qe qa qb qψ i book D up T κ tp kp u V nm model sep gap X phase l cap pa sp here
    exact ⟨↥i.val,inferInstance,Homeomorph.refl _,chartAt Ω,actualArmSpacetimeRead J₀ κ,fun p=>(W p).near,σ,μ,μ⁻¹,
       sp.symm,ss,mp,inv_pos.mpr mp,mul_inv_cancel₀ mp.ne',fun j=>(W j).chart,read σ ss pa sp,paid⟩
  · have mixed {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
         (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i))):
         C30RTod6TheActualSelectedPositiveEndHasTheSameRegisteredNativeAngularReaderForAllItsLateMeasuredRoots R₀ Cidx N₀ Qe book i D phase.action phase.ang κ:=by
      obtain ⟨G₀,A,W,ev,paid⟩:=c30rTod6_the_registered_mixed_positive_physical_caps_install_their_literal_native_flights_and_actual_central_material_readers_for_the_whole_late_double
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
#print axioms EMClassification.Tod4.c30rTod6_every_registered_positive_gravity_end_of_the_actual_physical_cap_roster_gives_its_own_native_regular_page_and_genuine_material_time_observer_on_the_original_filling_root
