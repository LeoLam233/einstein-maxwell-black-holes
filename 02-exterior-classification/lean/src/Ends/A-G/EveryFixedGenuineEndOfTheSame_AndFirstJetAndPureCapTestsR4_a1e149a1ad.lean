import C30RSeatEndsTheActualPositiveOrdinaryTravelCapKeepsItsOwnUnalteredAndInstalledPowerGraphFirstJetOnTheSameMeasuredAngularScreenR2
import C30RSeatEndsEitherActualMixedTravelCapKeepsBothOriginalPowerMarginsAndTheInstalledFirstJetOnItsIdenticalSignedMaterialWriterAndMeasuredAngleR3
import C30RSeatEndsTheSingleChosenExtremeTravelCapOwnsItsTrueUnchangedAndInstalledRayPressuresCurvaturesAndFirstJetInTheSameOriginalChargedGaussianDensityAndFlowR2
import C30RSeatEndsAllFourUnchangedPhysicalClockZeroWritersCarryTheSameSmoothCanonicalThreePotentialTraceOnTheirOwnGenuineChosenAngularAtlasR3
import C30RTod5TheChosenPositiveOrdinaryCapAndItsTrueOldTravelHaveTheirActualAngularDensitizedPressureData
import C30RTod5TheChosenExtremeOrdinaryCapAndItsTrueOldTravelHaveTheirActualAngularDensitizedPressureData
import C30RTod5EachChosenMixedPhysicalCapAndItsTrueOldTravelAlsoKeepTheSamePureCapAngularDensitizedPressureDataR2
import C30RTod5TheSameOriginalPhysicalClockPacketRosterKeepsItsActualJointAngularContinuityBeforeChoosingTheOldTravelCapR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


open Tod3.SpinObstruction.C30RSeatSpin
/-- A predicate of the actual already-chosen cap and angular readers, not
a second existential choice of an unrelated component or material label. -/
def OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{uFill}
 (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (i:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R i)
 (e₀ e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(time:M→ℝ)(l:ℝ)
 (ch:ChartedSpace Ω ↥i.val)(κ:ℝ):
 letI:=ch
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,C30RTod5ActualCommonCapAngularPhase X→
     (↥i.val→OpenPartialHomeomorph ↥i.val Ω)→Prop:=
 letI:=ch
 fun X phase θ=>
 (∃ (up:Bool)(T:ℝ)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(N:(z:ℝ×↥i.val)→TVec (V z))
     (model:ActualNativeCofinalNormalizedChargedGaussianModel R F i up T ch D.P u V N κ),
     let j:=fun(r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
     0<T ∧ (∀y∈i.val,F T y=y) ∧ θ=chartAt Ω ∧
     (∀v:↥(Ioo (0:ℝ) D.a)×↥i.val,∃h:j v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨j v.1.val (0,v.2),h⟩) ∧
     ((κ=0 ∧ OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms N₀ Qe R i D up ch j J₀ X) ∨
     (0<κ ∧ X.Γ=(fun _=>1) ∧ X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V ∧
      phase.action=D.P ∧ phase.ang=orientedStationaryTime up 1 ∧ phase.drift=0 ∧
      OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R i e₀ up κ T ch j time J₀ ∧
      OriginalChosenOrdinaryPositiveCapOwnsItsTrueUnchangedAndInstalledPowerAndJet.{_,_,uFill} N₀ Qe R i D up T κ ch u V N model X))) ∨
 (∃(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(hc:i.val⊆U),
     let φ:↥i.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,hc y.property⟩
     ∃hm:IsOpenEmbedding φ,
       OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uFill,_} adm N₀ Qe R i e ch l hm.isEmbedding.toHomeomorph D κ X phase θ) ∨
 OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uFill,_} adm N₀ Qe R i e ch l (Homeomorph.refl ↥i.val) D κ X phase θ

universe uFill
set_option maxHeartbeats 0 in
/-- Four actual possibilities of one fixed material count. In every
branch the genuine cap that will be installed belongs to the very
same selected physical zero event and angle structure; its causal
price applies to the real later switch, not a separate model. -/
theorem c30r_every_physical_end_of_one_fixed_counted_clock_chooses_the_same_cap_phase_and_angle_witness_for_its_unchanged_and_installed_barriers_angular_cancellation_and_untouched_causal_tests
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (sameA:adm.electric=N₀.electric)(sameB:adm.magnetic=N₀.magnetic)(sameT:adm.twist=N₀.twist)
    [Finite (edgeComponents R.sectionSet)]
    (i:edgeComponents R.sectionSet)[PreconnectedSpace ↥i.val][T2Space ↥i.val][CompactSpace ↥i.val]
    [Nonempty ↥i.val][SecondCountableTopology ↥i.val]
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃w:NativeChain ↥i.val 2,nativeDel2 ↥i.val w=z)
    (D:PhysicalReferenceForOneOriginalMark R i)
    (e₀:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet))}
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (J₀:ℝ→↥i.val→M)
    (pc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2))
    (phys:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
      adm Qe R F i D e₀ U.charted U.time.t J₀)
    (l:ℝ)(late:U.cut≤l)
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=J₀ s y):
    letI:=U.charted
    ∃ (κ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
      0≤κ ∧ C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=fun i:edgeComponents R.sectionSet=>↥i.val)
        N₀ Qe i U.chart l κ X phase θ ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X ∧
      OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill} adm N₀ Qe R F i D e₀ U.chart J₀ U.time.t l U.charted κ X phase θ ∧
      (∀j,j∈(θ j).source) ∧
      (∀j,ContMDiffOn PC PC ∞ (θ j) (θ j).source) ∧
      ∀j,ContMDiffOn PC PC ∞ (θ j).symm (θ j).target:=by
  classical
  letI:MeasurableSpace ↥i.val:=borel _
  letI:BorelSpace ↥i.val:=⟨rfl⟩
  let Goal (cCh:ChartedSpace Ω ↥i.val):Prop :=
    letI:=cCh
    ∃ (κ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
      0≤κ ∧ C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=fun i:edgeComponents R.sectionSet=>↥i.val)
        N₀ Qe i U.chart l κ X phase θ ∧ C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X ∧
      OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uFill} adm N₀ Qe R F i D e₀ U.chart J₀ U.time.t l cCh κ X phase θ ∧
      (∀j,j∈(θ j).source) ∧
      (∀j,ContMDiffOn PC PC ∞ (θ j) (θ j).source) ∧
      ∀j,ContMDiffOn PC PC ∞ (θ j).symm (θ j).target
  change Goal U.charted
  have tr0:∃tr:↥i.val→ℝ×ℝ×ℝ,∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(N₀.electric m,N₀.magnetic m,N₀.twist m)) atTop (𝓝 (tr y)):=by
    obtain ⟨tr,_,lim⟩:=each_of_the_four_actual_clock_zero_readers_of_one_canonical_roster_carries_its_own_smooth_original_potential_triple_without_an_external_horizon_value adm N₀ Qe R F i D e₀ U J₀ l late zero cycles phys
    exact ⟨tr,by simpa only [←sameA,←sameB,←sameT] using lim⟩
  rcases phys with plain|mixed
  · obtain ⟨up,ord,T,tp,per,ch,chEq,κ,u,V,N,model,base,shape⟩:=plain
    letI:=ch
    rcases shape with ⟨rfl,ex⟩|⟨kp,pos,_⟩
    · letI:IsManifold PC ∞ ↥i.val:=model.2.1
      let J:=fun (r:ℝ)(y:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
      have weaken:OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut
          R i D up ch J U.time.t J₀:=by
        obtain ⟨A,owns,g,gsm,gp,ge,a₀,an,balance,gs,pos,pde,normalized,invP,rm,
          W,Φ,drift,flow,zero,ic,add,inv,gram,per,actual,commun,flight,lim,jets,timeRead,writeRead,_⟩:=ex
        exact ⟨A,owns,g,gsm,gp,ge,a₀,an,balance,gs,pos,pde,normalized,invP,rm,
          W,Φ,drift,flow,zero,ic,add,inv,gram,per,actual,commun,flight,lim,jets,timeRead,writeRead⟩
      obtain ⟨X,x,spec,ang,power⟩:=c30r_one_actual_extreme_end_keeps_the_same_causal_cap_and_exact_physical_fields_on_which_the_true_old_and_installed_barriers_and_the_full_first_jet_are_paid
        N₀ Qe R qa qb qψ i D up T tp ⟨T,tp,per⟩ ch u V N model cycles U.chart l U.time.t J₀ weaken tr0 zero
      exact (congrArg Goal chEq).mpr ⟨0,X,x,chartAt Ω,le_rfl,spec,ang,Or.inl ⟨up,T,u,V,N,model,tp,per,rfl,base,Or.inl ⟨rfl,power⟩⟩,mem_chart_source Ω,
        fun j=>contMDiffOn_chart (I:=PC) (x:=j),fun j=>contMDiffOn_chart_symm (I:=PC) (x:=j)⟩
    · letI:IsManifold PC ∞ ↥i.val:=model.2.1
      obtain ⟨X,x,spec,ang,gam,screen,act,velo,drift,power⟩:=c30r_the_single_normalized_positive_gravity_material_end_chooses_the_cap_used_in_its_old_time_test_and_in_its_signed_model_and_raw_power_graph_first_jets
        N₀ Qe R qa qb qψ i D up T κ tp kp ch u V N model ⟨T,tp,per⟩ e₀ U.chart l U.time.t J₀ pos zero
      exact (congrArg Goal chEq).mpr ⟨κ,X,x,chartAt Ω,kp.le,spec,ang,Or.inl ⟨up,T,u,V,N,model,tp,per,rfl,base,Or.inr ⟨kp,gam,screen,act,velo,drift,pos,power⟩⟩,mem_chart_source Ω,
        fun j=>contMDiffOn_chart (I:=PC) (x:=j),fun j=>contMDiffOn_chart_symm (I:=PC) (x:=j)⟩
  · obtain ⟨notOrd,k,U₀,b,B,uo,du,dyn,owned,shape⟩:=mixed
    rcases shape with ⟨contained,emb,origin,full⟩|⟨hit,miss,partialData⟩
    · let φ:↥i.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,contained y.property⟩
      let mark:↥i.val≃ₜ↥(range φ):=emb.isEmbedding.toHomeomorph
      obtain ⟨κ,X,phase,θ,kp,travel,ang,price,own,forward,back⟩:=c30r_the_very_same_fully_or_partly_attained_travel_cap_pays_causal_tests_angular_cancellation_and_both_actual_unchanged_and_installed_power_curvatures_and_first_jet
        adm N₀ Qe R i U l mark D qa qb qψ late pc J₀ full zero
      exact ⟨κ,X,phase,θ,kp,travel,ang,Or.inr (Or.inl ⟨U₀,b,contained,emb,price⟩),own,forward,back⟩
    · obtain ⟨κ,X,phase,θ,kp,travel,ang,price,own,forward,back⟩:=c30r_the_very_same_fully_or_partly_attained_travel_cap_pays_causal_tests_angular_cancellation_and_both_actual_unchanged_and_installed_power_curvatures_and_first_jet
        adm N₀ Qe R i U l (Homeomorph.refl _) D qa qb qψ late pc J₀ partialData zero
      exact ⟨κ,X,phase,θ,kp,travel,ang,Or.inr (Or.inr price),own,forward,back⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_every_physical_end_of_one_fixed_counted_clock_chooses_the_same_cap_phase_and_angle_witness_for_its_unchanged_and_installed_barriers_angular_cancellation_and_untouched_causal_tests
