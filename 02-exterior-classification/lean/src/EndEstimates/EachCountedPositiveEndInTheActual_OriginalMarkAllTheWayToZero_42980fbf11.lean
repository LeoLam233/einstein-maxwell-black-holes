import C30RTod6TheClosedCofinalGraphsPassTheirNativeBaseLapsesToTheTrueUnitBaseNormalOfTheVerySameUncutZeroSectionAtAllMarkedPoints
import C30RTod6TheActualCountedPositiveGravityMemberOfTheSameSharpFillingPaysItsOriginalCorotatingTimeDirectionEverywhereOnTheClosedShoulderAtAllParametersWithoutSeparatelySuppliedWritersR2
namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6ActualFinitePriceQuotientCharts : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

/-- Read the positive Ernst denominator on the actual counted end from its own
already selected clock and cap package. The ordinary reverse hand, a wholly
attained mixed end and a partly attained end all use their original zero orbit.
One radius and one amount precede every graph, s∈[0,1], and every true mark. -/
theorem c30rTod6_the_original_matched_choice_of_each_actual_positive_end_itself_pays_the_single_uniform_horizontal_Ernst_denominator_for_all_physical_graphs_at_every_mark
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val](D:PhysicalReferenceForOneOriginalMark R i)
    (e₀ e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(time:M→ℝ)
    (l κ:ℝ)(kp:0<κ)(ch:ChartedSpace Ω ↥i.val)
    (zero:∀t>l,∀y,(N₀.product (0,e.symm (t,y))).val=J₀ t y):
    letI:=ch
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X)
      (θ:↥i.val→OpenPartialHomeomorph ↥i.val Ω),
     OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R F i D e₀ e J₀ time l ch κ X phase θ →
     ∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀p∈e.source,(e p).1= -Real.log ρ→
       ∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,a≤(c30rPhysicalReadout N₀ Qe s w p).2.1:=by
  classical
  letI:=ch
  intro X phase θ chosen
  have send:
      (∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀y:↥i.val,∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,
         a≤(c30rPhysicalReadout N₀ Qe s w (e.symm (-Real.log ρ,y))).2.1)→
       ∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀p∈e.source,(e p).1= -Real.log ρ→
         ∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,a≤(c30rPhysicalReadout N₀ Qe s w p).2.1:=by
    rintro ⟨r,rp,a,ap,rate⟩
    refine ⟨r,rp,a,ap,?_⟩
    intro ρ hρ p ps read s ss w
    have atMark:e.symm (-Real.log ρ,(e p).2)=p:=by rw [←read];exact e.left_inv ps
    simpa only [atMark] using rate ρ hρ (e p).2 s ss w
  apply send
  rcases chosen with ordinary|both
  · obtain ⟨up,T,u,V,nm,model,tp,_,_,_,branch⟩:=ordinary
    rcases branch with ⟨bad,_⟩|⟨_,_,_,_,_,_,actualClock,_⟩
    · exact ((ne_of_gt kp) bad).elim
    apply c30rTod6_every_real_ordinary_gaussian_clock_in_either_hand_pays_one_unscaled_Ernst_lower_price_on_its_actual_whole_marked_log_tail
      N₀ Qe qa qb qψ R i up T tp D ch u V nm κ kp model (fun z=>e.symm z) l
    intro t ht y
    exact (zero t ht y).trans (actualClock.2.2.2.2 t y)
  · have mixed {Z:Type uM}[TopologicalSpace Z](m:↥i.val≃ₜZ)
        (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R i e ch l m D κ X phase θ):
        ∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀y:↥i.val,∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,
         a≤(c30rPhysicalReadout N₀ Qe s w (e.symm (-Real.log ρ,y))).2.1:=by
      obtain ⟨η,G,A,_,ep,_,event,move,pa,_,_,_,_,_,hm,_⟩:=h
      letI:IsManifold PC ∞ ↥i.val:=hm
      have cr:Set.range (fun y:↥i.val=>m y)=Set.univ:=Set.range_eq_univ.mpr m.surjective
      letI:CompactSpace Z:=⟨by rw [←cr];exact isCompact_range m.continuous⟩
      let action:=fun z:ℝ×Z=>m (D.P.eval z.1 (m.symm z.2))
      have bc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=by rw [←pa];exact phase.smooth.continuous
      have fc:Continuous action:=m.continuous.comp (bc.comp (continuous_fst.prodMk (m.symm.continuous.comp continuous_snd)))
      have id₀(y:Z):action (0,y)=y:=by change m (D.P.eval 0 (m.symm y))=y;rw [D.P.zero,m.apply_symm_apply]
      have flight(p:Ω)(pp:p∈truePositiveNormalSquare η)(t:ℝ)
          (sides:(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2)∈truePositiveNormalSquare η)(y:Z):
          G ((Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2),action (t,y))=H.flow.eval t (G (p,y)):=by
        have same:=(move t p pp sides (m.symm y)).symm
        simpa only [action,clockedOriginalNormalMove,m.apply_symm_apply] using same
      exact c30rTod6_both_types_of_actual_mixed_positive_ends_pay_one_original_Ernst_lower_price_on_their_whole_marked_log_tails_in_the_same_physical_receipt
        N₀ Qe qa qb qψ m G κ η ep action fc id₀ flight A e.symm l event
    rcases both with full|part
    · obtain ⟨U,b,inc,openMap,h⟩:=full
      exact mixed openMap.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_matched_choice_of_each_actual_positive_end_itself_pays_the_single_uniform_horizontal_Ernst_denominator_for_all_physical_graphs_at_every_mark
