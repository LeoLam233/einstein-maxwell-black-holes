import C30RTod6TheSameChosenOrdinaryOrEitherMixedPositiveCapSuppliesOneTrueUnscaledSignedLorentzAndRotatingClockRoomAtEveryOriginalAngularMarkForItsOwnFinalSectionR2
import C30RTod5OneActuallyMatchedPositiveGaussianClockKeepsItsOriginalCapAndPaysBothOldAndActivePhysicalTravelInItsNativeAnglesR5
import C30RTod5TheSameMixedCapAngleAndPhysicalRindlerRoomsGiveOneFinitePositiveOldTravelWidthBeforeTheActualCutoffR3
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
local instance c30rTod6NativeSignedOriginalOrbitChartMF {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualMFCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualMFCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin

private theorem actualPhysicalAngularPeriodFromOriginalFourFieldsMF
    
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)(D:PhysicalReferenceForOneOriginalMark R₀ i)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(time:M→ℝ)(z:ℝ→↥i.val→M)
    (strong:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R₀ F i D e time z):
    ∃T>0,∀y,D.P.eval T y=y:=by
  rcases strong with ordinary|mixed
  · obtain ⟨up,_,T,Tp,per,ch₀,κ,u,Vg,n,model,_⟩:=ordinary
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
private theorem realPhysicalRotationEqualityMF {Y₀:Type*}(P Q':StationaryFlow Y₀)(h:∀t y,P.eval t y=Q'.eval t y):P=Q':=by
 cases P;cases Q';congr;funext t y;exact h t y
theorem c30rTod6_the_ordinary_and_both_mixed_members_of_the_original_final_section_pay_the_same_unscaled_signed_sectors_and_original_timelike_travel_from_the_already_counted_four_fields
    [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (strong:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R₀ F i D original U.time.t j₀)
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    C30RTod6TheOriginalPositiveAngularBookOwnsAllItsTrueUnscaledFiniteSpacetimeCharts N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l ∧
    C30RTod5ActualOldInnerPhysicalTravel N₀ (book.log (some i)) l κ X phase:=by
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
    have phaseEq : c30rTod6NativeFiniteClockPhase phase.action phase.ang σ=D.P:=realPhysicalRotationEqualityMF _ _ (read σ ss pa sp)
    constructor
    · intro y
      letI:IsManifold PC ∞ ↥i.val:=model.2.1
      letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
      obtain ⟨A,W,book₀⟩:=EMClassification.C30RSeatEnds.the_same_physical_ordinary_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range N₀ Qe qa qb qψ gap R₀ i up T tp D (book.ch (some i)) u V nm κ kp model (book.log (some i)) l here y
      have sign:σ=(if up then 1 else -1):=by cases up <;> rfl
      refine ⟨chartAt Ω y,actualArmSpacetimeRead J₀ κ y,W.g,A.G,W.O,σ,μ,μ⁻¹,sp.symm,ss,mp,inv_pos.mpr mp,mul_inv_cancel₀ mp.ne',phaseEq,
        mem_chart_source Ω y,contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=PC) (n:=∞) (chart_mem_atlas Ω y)),?_⟩
      rw [sign];exact book₀

    · letI:IsManifold PC ∞ ↥i.val:=model.2.1
      obtain ⟨X',P',g₁,g₂,pact,pang,drift,_,w,wp,oldTravel⟩:=
        c30rTod5_the_fixed_positive_ordinary_cap_keeps_its_original_measured_angular_screen_and_supplies_a_real_timelike_corotating_curve_on_its_whole_original_deep_end_with_its_original_vanishing_second_drift
          N₀ R₀ i D up T κ tp kp (book.ch (some i)) u V nm model (book.log (some i)) l here
      refine ⟨w,wp,?_⟩
      intro r hr rw₀ y speed curve
      have st : speed=phase.ang:=if_neg kp.ne'
      have rq:=oldTravel r hr rw₀ y
      change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
      have ce:curve=(fun t:ℝ=>(N₀.product (t,(book.log (some i)).symm (r,P'.action.eval (-(P'.ang*t)) y))).val):=by
        funext t
        change (N₀.product (t,(book.log (some i)).symm (r,phase.action.eval (-speed*t) y))).val=(N₀.product (t,(book.log (some i)).symm (r,P'.action.eval (-(P'.ang*t)) y))).val
        simp only [st,pa,sp,pact,pang,neg_mul]
      rw [ce]
      exact rq
  · have mixed {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
         (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i))):
         C30RTod6TheOriginalPositiveAngularBookOwnsAllItsTrueUnscaledFiniteSpacetimeCharts N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l ∧
         C30RTod5ActualOldInnerPhysicalTravel N₀ (book.log (some i)) l κ X phase:=by
      obtain ⟨η,G₀,A₀,kp,ep,finite,event,move,phaseAct,phaseSign,dr,Γone,ar,sc,hm,data⟩:=
        c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i)) h
      letI:IsManifold PC ∞ ↥i.val:=hm
      letI:IsManifold PC ∞ (Ang (some i)):=hm
      letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
      letI:CompactSpace Z:=⟨by simpa only [mark.surjective.range_eq] using isCompact_range mark.continuous⟩
      let A:=fun c:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A₀ c)
      obtain ⟨T,tp,per⟩:=actualPhysicalAngularPeriodFromOriginalFourFieldsMF R₀ F i D original U.time.t j₀ strong
      have pc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=by rw [←phaseAct];exact phase.smooth.continuous
      obtain ⟨W,_,_,_⟩:=the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits adm N₀ Qe qa qb qψ U l late mark D.P pc G₀ κ T η kp tp ep per (fun p hp s hs=>move s p hp hs) event A
      have kinv(c:Z):let k:=mark.toOpenPartialHomeomorph.trans (A c).θ;ContMDiffOn PC PC ∞ k.symm k.target:=by
        have us:=U.smooth
        rw [sameCh] at us
        have f:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N₀ U.chart U.low l (U.deep.le.trans late) U.target us mark (A₀ c) event
        exact f.2.2.1
      have phaseEq:c30rTod6NativeFiniteClockPhase phase.action phase.ang 1=D.P:=realPhysicalRotationEqualityMF _ _ (read 1 (by norm_num) phaseAct phaseSign)
      constructor
      · intro z
        let k:=mark.toOpenPartialHomeomorph.trans (A (mark z)).θ
        refine ⟨k,(A (mark z)).X,(W (mark z)).g,(A (mark z)).g,(W (mark z)).O,1,1,1,phaseSign.symm,by norm_num,zero_lt_one,zero_lt_one,one_mul _,phaseEq,
          ⟨mem_univ _,(A (mark z)).use (A (mark z)).center⟩,kinv _,?_⟩
        apply EMClassification.C30RSeatEnds.the_same_physical_mixed_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range N₀ Qe qa qb qψ gap (book.log (some i)) mark G₀ D.P κ T η l kp tp ep pc per _ _ (mark z) (A (mark z)) (W (mark z)) (A (mark z)).center
        · intro p hp t ht y
          have hq:clockedOriginalNormalMove κ t p∈truePositiveNormalSquare η:=by simpa only [clockedOriginalNormalMove,neg_mul] using ht
          have idMove:clockedOriginalNormalMove κ t p=(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2):=by
            apply Prod.ext <;> simp [clockedOriginalNormalMove,neg_mul]
          have replaceMove:=congrArg (fun q':Ω=>G₀ (q',mark (D.P.eval t y))) idMove.symm
          exact replaceMove.trans (move t p hp hq y).symm
        · intro r hr y
          rw [same];exact event r (hr) y

      · have flight (r:ℝ)(rh:r∈Ioo (0:ℝ) η)(t:ℝ)(y:↥i.val)
             (hmoved:(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η):
             H.flow.eval t (G₀ ((r,r),mark y))=G₀ ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (D.P.eval t y)):=by
          have eMove:clockedOriginalNormalMove κ t (r,r)=(r*Real.exp (κ*t),r*Real.exp (-(κ*t))):=by
            apply Prod.ext <;> simp [clockedOriginalNormalMove,mul_comm,neg_mul]
          have m:=move t (r,r) ⟨rh,rh⟩ (eMove.symm ▸ hmoved) y
          rw [eMove] at m
          exact m
        obtain ⟨A',X',P',θ',F',K',d,pact,pang,drift,gamma,dp,cover,comp,oldTravel,_⟩:=
          c30rTod5_the_actual_mixed_rim_installs_its_one_native_cap_with_a_finite_positive_width_for_its_unchanged_timelike_original_travel
            adm N₀ U l late mark G₀ κ η kp ep finite event D.P pc flight
        refine ⟨d,dp,?_⟩
        intro r hr rd y speed curve
        have st : speed=phase.ang:=if_neg kp.ne'
        have rq:=oldTravel r hr rd y
        change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
        have ce:curve=(fun t:ℝ=>(N₀.product (t,U.chart.symm (r,D.P.eval (-((1:ℝ)*t)) y))).val):=by
          funext t
          change (N₀.product (t,(book.log (some i)).symm (r,phase.action.eval (-speed*t) y))).val=(N₀.product (t,U.chart.symm (r,D.P.eval (-((1:ℝ)*t)) y))).val
          simp only [st,phaseAct,phaseSign,neg_mul,same]
        rw [ce]
        dsimp only at rq
        rw [pact,pang] at rq
        exact rq
    rcases bothMixed with full|part
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_ordinary_and_both_mixed_members_of_the_original_final_section_pay_the_same_unscaled_signed_sectors_and_original_timelike_travel_from_the_already_counted_four_fields
