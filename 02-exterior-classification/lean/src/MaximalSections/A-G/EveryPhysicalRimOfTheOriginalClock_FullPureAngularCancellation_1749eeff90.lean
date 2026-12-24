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

set_option maxHeartbeats 0 in
/-- Four actual possibilities of one fixed material count. In every
branch the genuine cap that will be installed belongs to the very
same selected physical zero event and angle structure; its causal
price applies to the real later switch, not a separate model. -/
theorem c30rTod5_every_physical_rim_of_this_one_matched_clock_chooses_its_actual_old_travel_cap_and_its_pure_cap_cancellation_in_the_same_receiving_angles
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    [Finite (edgeComponents R.sectionSet)]
    (i:edgeComponents R.sectionSet)[PreconnectedSpace ↥i.val][T2Space ↥i.val][CompactSpace ↥i.val]
    [Nonempty ↥i.val][SecondCountableTopology ↥i.val]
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
      (∀j,j∈(θ j).source) ∧
      (∀j,ContMDiffOn PC PC ∞ (θ j) (θ j).source) ∧
      ∀j,ContMDiffOn PC PC ∞ (θ j).symm (θ j).target
  change Goal U.charted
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
      obtain ⟨X,x,spec,ang⟩:=c30rTod5_the_actual_degenerate_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests_and_its_pure_cap_angular_cancellation
        N₀ Qe R i D up T tp ⟨T,tp,per⟩ ch u V N model U.chart l U.time.t J₀ weaken zero
      exact (congrArg Goal chEq).mpr ⟨0,X,x,chartAt Ω,le_rfl,spec,ang,mem_chart_source Ω,
        fun j=>contMDiffOn_chart (I:=PC) (x:=j),fun j=>contMDiffOn_chart_symm (I:=PC) (x:=j)⟩
    · letI:IsManifold PC ∞ ↥i.val:=model.2.1
      obtain ⟨X,x,spec,ang⟩:=c30rTod5_the_actual_positive_gravity_ordinary_clock_chooses_one_cap_with_both_old_section_travel_tests_and_its_pure_cap_angular_cancellation
        N₀ Qe R i D up T κ tp kp ch u V N model e₀ U.chart l U.time.t J₀ pos zero
      exact (congrArg Goal chEq).mpr ⟨κ,X,x,chartAt Ω,kp.le,spec,ang,mem_chart_source Ω,
        fun j=>contMDiffOn_chart (I:=PC) (x:=j),fun j=>contMDiffOn_chart_symm (I:=PC) (x:=j)⟩
  · obtain ⟨notOrd,k,U₀,b,B,uo,du,dyn,owned,shape⟩:=mixed
    rcases shape with ⟨contained,emb,origin,full⟩|⟨hit,miss,partialData⟩
    · let φ:↥i.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,contained y.property⟩
      let mark:↥i.val≃ₜ↥(range φ):=emb.isEmbedding.toHomeomorph
      exact c30rTod5_one_actual_marked_mixed_rim_pays_both_old_section_tests_and_pure_cap_angular_cancellation_from_its_own_original_clock_and_native_cap
        (Y:=fun j:edgeComponents R.sectionSet=>↥j.val)
        adm N₀ Qe i U l late mark D.P pc J₀ full zero
    · exact c30rTod5_one_actual_marked_mixed_rim_pays_both_old_section_tests_and_pure_cap_angular_cancellation_from_its_own_original_clock_and_native_cap
        (Y:=fun j:edgeComponents R.sectionSet=>↥j.val)
        adm N₀ Qe i U l late (Homeomorph.refl _) D.P pc J₀ partialData zero

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_physical_rim_of_this_one_matched_clock_chooses_its_actual_old_travel_cap_and_its_pure_cap_cancellation_in_the_same_receiving_angles
