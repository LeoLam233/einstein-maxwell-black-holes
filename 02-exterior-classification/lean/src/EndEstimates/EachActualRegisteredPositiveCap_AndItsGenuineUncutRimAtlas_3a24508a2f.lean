import C30RTod6EveryTrueOrdinaryOrMarkedMixedPositiveEndPaysItsOwnOriginalWholeCompactAngularBookOfFixedRadiusLapsesWithBothBaseNormalSigns
import C30RTod6TheAttainedAndMissingCornerMembersOfOneActualRimRosterProduceTheirOwnSignedPhysicalAngularReceiversAndOneCofinalNormalBoundFromTheirOriginalClockAndEnteredEvents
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
local instance c30rTod6RegisteredHeightOrbitChartIS {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualISCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualISCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin

private theorem angularPeriodIS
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

def C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×Y))(P act:StationaryFlow Y)(speed κ l:ℝ):Prop:=
 ∃(k:Y→OpenPartialHomeomorph Y Ω)(X:Y→E→M)(σ μ ν:ℝ),σ=speed ∧ σ^2=1 ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧
 c30rTod6NativeFiniteClockPhase act speed σ=P ∧
 (∀i:Y,i∈(k i).source ∧ ContMDiffOn PC PC ∞ (k i).symm (k i).target) ∧
 ∀ B lo:ℝ,0≤B→l≤lo→c30rTod6TheSameOriginalPositiveEndSuppliesItsParametricAngularProofBook.{uM,_,_,_}
 Qe N e (c30rTod6NativeFiniteClockPhase act speed σ) (fun i=>k i.2) (fun i=>X i.2) κ μ ν B σ lo

private theorem flowEqIS {Y₀:Type*}(P Q':StationaryFlow Y₀)(h:∀t y,P.eval t y=Q'.eval t y):P=Q':=by
 cases P;cases Q';congr;funext t y;exact h t y

theorem c30rTod6_every_registered_positive_gravity_cap_in_the_same_sharp_filling_has_its_own_fixed_sphere_lapse_book_on_the_actual_native_rotation_clock_before_solving_any_of_its_compact_equations
    [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D original U.charted U.time.t j₀)
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase physical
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
    have phaseEq : c30rTod6NativeFiniteClockPhase phase.action phase.ang σ=D.P:=flowEqIS _ _ (read σ ss pa sp)
    refine ⟨chartAt Ω,actualArmSpacetimeRead J₀ κ,σ,μ,μ⁻¹,sp.symm,ss,mp,inv_pos.mpr mp,mul_inv_cancel₀ mp.ne',phaseEq,?_,?_⟩
    · intro y
      letI:IsManifold PC ∞ ↥i.val:=model.2.1
      letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
      exact ⟨mem_chart_source Ω y,contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=PC) (n:=∞) (chart_mem_atlas Ω y))⟩
    · intro B lo bp low
      rw [phaseEq]
      have sign:σ=(if up then 1 else -1):=by cases up <;> rfl
      rw [sign]
      exact c30rTod6_one_fixed_comparison_sphere_book_is_chosen_on_the_actual_entire_positive_ordinary_end_in_either_original_time_orientation_before_any_admitted_maximal_roots N₀ Qe qa qb qψ gap R₀ i up T tp D (book.ch (some i)) u V nm κ kp model (book.log (some i)) lo (fun r hr=>here r (low.trans_lt hr)) B bp
  · have mixed {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
         (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i))):
         C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l:=by
      obtain ⟨η,G₀,A₀,kp,ep,finite,event,move,phaseAct,phaseSign,dr,Γone,ar,sc,hm,data⟩:=
        c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i)) h
      letI:IsManifold PC ∞ ↥i.val:=hm
      letI:IsManifold PC ∞ (Ang (some i)):=hm
      letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
      letI:CompactSpace Z:=⟨by simpa only [mark.surjective.range_eq] using isCompact_range mark.continuous⟩
      let A:=fun c:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A₀ c)
      obtain ⟨T,tp,per⟩:=angularPeriodIS R₀ adm Qe F i D original U.charted U.time.t j₀ strong
      have pc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=by rw [←phaseAct];exact phase.smooth.continuous
      obtain ⟨W,_,_,_⟩:=the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits adm N₀ Qe qa qb qψ U l late mark D.P pc G₀ κ T η kp tp ep per (fun p hp s hs=>move s p hp hs) event A
      have kinv(c:Z):let k:=mark.toOpenPartialHomeomorph.trans (A c).θ;ContMDiffOn PC PC ∞ k.symm k.target:=by
        have us:=U.smooth
        rw [sameCh] at us
        have f:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N₀ U.chart U.low l (U.deep.le.trans late) U.target us mark (A₀ c) event
        exact f.2.2.1
      have phaseEq:c30rTod6NativeFiniteClockPhase phase.action phase.ang 1=D.P:=flowEqIS _ _ (read 1 (by norm_num) phaseAct phaseSign)
      refine ⟨fun j=>mark.toOpenPartialHomeomorph.trans (A (mark j)).θ,fun j=>(A (mark j)).X,1,1,1,phaseSign.symm,by norm_num,zero_lt_one,zero_lt_one,one_mul _,phaseEq,?_,?_⟩
      · intro y
        exact ⟨⟨mem_univ _,(A (mark y)).use (A (mark y)).center⟩,kinv (mark y)⟩
      · intro B lo bp low
        rw [phaseEq]
        refine c30rTod6_the_actual_attained_and_nonattained_mixed_ends_both_have_one_closed_parameter_compact_sphere_book_of_base_lapses_with_their_original_mark_and_no_fictitious_corner N₀ Qe qa qb qψ gap (book.log (some i)) mark G₀ D.P κ T η lo kp tp ep pc per ?_ ?_ A W B bp
        · intro p hp t ht y
          have hq:clockedOriginalNormalMove κ t p∈truePositiveNormalSquare η:=by simpa only [clockedOriginalNormalMove,neg_mul] using ht
          have idMove:clockedOriginalNormalMove κ t p=(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2):=by
            apply Prod.ext <;> simp [clockedOriginalNormalMove,neg_mul]
          have replaceMove:=congrArg (fun q':Ω=>G₀ (q',mark (D.P.eval t y))) idMove.symm
          exact replaceMove.trans (move t p hp hq y).symm
        · intro r hr y
          rw [same];exact event r (low.trans_lt hr) y
    rcases bothMixed with full|part
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_every_registered_positive_gravity_cap_in_the_same_sharp_filling_has_its_own_fixed_sphere_lapse_book_on_the_actual_native_rotation_clock_before_solving_any_of_its_compact_equations
