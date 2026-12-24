import C30RTod5TheGenuineZeroGravityMemberOfItsAlreadySolvedOriginalClockRosterPaysTheWholeNativeOldJacobiLapseTraceWithoutChoosingAnotherMaterialEndR2
import C30RTod5TheOriginalSelectedOrdinaryPositiveGravityEndItselfPaysTheWholeSameOldJacobiTraceInItsOwnNormalizedLogarithmicChart
import C30RTod5TheSameOriginalFullOrPartialMixedFiniteEndPaysTheActualOldJacobiTraceOnItsWholeNativeLogarithmicCollar

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- Each case reads the already chosen physical source of this one
old solution in its own actual normalized log room. The positive
source uses the bounded old roof and the zero source its original
power rate. No new end, old graph, Ka, or clocks are chosen. -/
theorem c30rTod5_all_original_choices_in_the_same_actual_old_book_pay_their_whole_normalized_Jacobi_lapse_trace
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(one:N.a=1)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    (nA:N.electric=Qe.a)(nB:N.magnetic=Qe.b)(nP:N.twist=Qe.ψ)
    {f:Q→ℝ}{k:OpenPartialHomeomorph Q V₃}
    (K:RestMassActualOneGraphNativeADMBook H τ N f k)(tag:K.hasNativeWindows)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[T2Space ↥i.val][CompactSpace ↥i.val][Nonempty ↥i.val][PreconnectedSpace ↥i.val]
    [SecondCountableTopology ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (raw:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(l s₀ B κ:ℝ)(B0:0≤B)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (zero:∀s>l,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y)
    (pc:Continuous (fun p:ℝ×↥i.val=>D.P.eval p.1 p.2))
    (period:∃T>0,∀y,D.P.eval T y=y):
    letI:=U.charted
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N f
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill}
      adm N Qe R P i D raw U.chart J₀ U.time.t l U.charted κ X phase θ→
    C30RTod5ActualOldInnerPhysicalTravel N U.chart l κ X phase→
    ContMDiff CutModel RModel ∞ f→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H f q))→
    (0<κ→∀q∈U.chart.source,s₀≤(U.chart q).1→|f q|≤B)→
    (κ=0→∀q∈U.chart.source,s₀≤(U.chart q).1→|f q|≤B+17*(Real.exp (-(U.chart q).1))^(-(1/2:ℝ)))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ∀ε>0,∃d:ℝ,∀q∈U.chart.source,d<(U.chart q).1→|K.N q|<ε:=by
  classical
  letI:=U.charted
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  intro S X phase θ own travel fs ss law posht zeroht sp
  by_cases kz:κ=0
  · subst κ
    exact c30rTod5_one_fixed_zero_gravity_member_of_the_actual_original_old_book_produces_its_own_whole_normalized_Jacobi_lapse_trace_from_the_same_selected_cap
      adm N Qe one nA nB nP K tag R P i D old U raw J₀ l s₀ B cycles zero X phase θ own fs ss law (zeroht rfl) sp
  rcases own with ordinary|mixed
  · obtain ⟨up,T,u,V,n,model,Tp,_,_,_,kind⟩:=ordinary
    rcases kind with ex|pos
    · exact False.elim (kz ex.1)
    obtain ⟨kp,_,_,ac,an,_,phys,_⟩:=pos
    let J:=fun (r:ℝ)(p:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V p,r • n p)
    let σ:=orientedStationaryTime up 1
    have event(s:ℝ)(hs:s>l)(y:↥i.val):(N.product (0,U.chart.symm (s,y))).val=
        J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y):=
      (zero s hs y).trans (phys.2.2.2.2 s y)
    have flight:∃η>0,∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥i.val,∀t,H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2):=by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ηp,move⟩:=model
      refine ⟨η,ηp,?_⟩
      intro r hr v t
      have e:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
      have q:=((move r ⟨(neg_lt_zero.mpr ηp).trans hr.1,hr.2⟩ v).2.1 (σ*t)).symm
      rwa [e] at q
    obtain ⟨η,ηp,fly⟩:=flight
    exact c30rTod5_the_same_true_normalized_ordinary_positive_gravity_end_carries_the_whole_native_old_Jacobi_lapse_trace_with_its_original_old_cap
      adm N one Qe qa qb qψ K tag R i D up T κ Tp kp U.charted u V n model U.chart U.low l s₀ B η B0 ηp
      U.target U.smooth.2 fly event X phase travel ac an fs ss law sp (posht kp)
  · have both {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
        (own:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uFill,_}
          adm N Qe R i U.chart U.charted l mark D κ X phase θ):
        ∀ε>0,∃d:ℝ,∀q∈U.chart.source,d<(U.chart q).1→|K.N q|<ε:=by
      obtain ⟨η,G,A,kp,ηp,_,event,flow,ac,an,_,_,_,_,hm,_⟩:=own
      letI:IsManifold I₂ ∞ ↥i.val:=hm
      obtain ⟨T,Tp,per⟩:=period
      have motion(p:Ω)(hp:p∈truePositiveNormalSquare η)(s:ℝ)
          (hs:(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η)(y:Z):
          G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),mark (D.P.eval s (mark.symm y)))=
            H.flow.eval s (G (p,y)):=by
        have q:=flow s p hp (by simpa only [clockedOriginalNormalMove,mul_comm] using hs) (mark.symm y)
        simpa only [clockedOriginalNormalMove,mul_comm,mark.apply_symm_apply] using q.symm
      exact c30rTod5_either_actual_mixed_finite_end_of_this_same_old_book_pays_its_whole_normalized_native_Jacobi_trace_without_assuming_a_smooth_virtual_marking
        adm N one Qe qa qb qψ K tag U.chart mark G D.P κ T U.low l s₀ B η kp Tp B0 ηp per pc A
        U.target U.smooth.2 U.smooth.1 motion event X phase travel ac an fs ss law sp (posht kp)
    rcases mixed with full|partialData
    · obtain ⟨B,v,h,openEmb,own⟩:=full
      exact both openEmb.isEmbedding.toHomeomorph own
    · exact both (Homeomorph.refl _) partialData

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_all_original_choices_in_the_same_actual_old_book_pay_their_whole_normalized_Jacobi_lapse_trace
