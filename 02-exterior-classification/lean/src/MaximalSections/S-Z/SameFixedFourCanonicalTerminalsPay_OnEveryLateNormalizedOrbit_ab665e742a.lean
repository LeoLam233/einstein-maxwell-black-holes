import C30RTod5TheRealNormalizedInverseClockOnTheSameActualCountedEndHasItsOwnUniformDeepOrbitLimitR2
import C30RTod5ACofinalNativePhysicalClockAndItsOwnLateChartGiveTheExactInnerRimPacketWithNoClockChoiceR2
import C30RSeatEndsTheFourActualClockPacketsRetainTheirChosenOrdinaryGaussianAngularStructureAndTheLabelledAllTimePhysicalRindlerTransportOfBothMixedBranches
import C30RSeatEndsThePhysicalOriginalPositiveGravityMembersOfOneBareActualCanonicalErnstRimBookHaveTheirUniformNegativeClockSquareOnEveryActualDeepOrbitR4
import C30RSeatEndsEveryActualCountedDegenerateTerminalWithItsOwnUnchangedNormalizedFieldsAndClockZeroEventsHasOnePhysicalNegativeInverseClockMarginOnTheEntireDeepOrbitTubeForAllCanonicalParametersR7
import C30RSeatSpin.OriginalPhysicalOneActualNormalizedClockIsArbitrarilyDeepOnItsSameOldMarkedLogarithmicEnd

namespace EMClassification.Tod4
open Set Filter Function Topology WedgeEdge C30RSeatEnds ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.Recovery Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)

private theorem tod5_same_marked_mixed_forget_only_explicit_motion
    {C K:Type*}[TopologicalSpace C][TopologicalSpace K]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (P:StationaryFlow C)(mark:C→K)(T:M→ℝ)(z:ℝ→C→M)
    (raw:OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe P mark T z):
    OriginalMixedTerminalHasOneCanonicalSharpAllParameterMetricFamilyOnItsVerySamePhysicalFieldCoverClockAndTimeZeroCut H adm Qe P mark T z:=by
  obtain ⟨cm,im,sm,κ,T₀,a,η,Y,X,ρ,kp,tp,ap,ae,ep,per,atlas,pot,sharp,time,cut,eq,pr,ret,_⟩:=raw
  exact ⟨cm,im,sm,κ,T₀,a,η,Y,X,ρ,kp,tp,ap,ae,ep,per,atlas,pot,sharp,time,cut,eq,pr,ret⟩

set_option maxHeartbeats 0 in
/-- The true more deeply matched part of the same counted clock suffices for
the quantitative physical inverse estimate. The receiver, angle, time and
zero curve are unchanged. This applies to both genuinely mixed kinds, the
positive ordinary end and the degenerate charged Gaussian end. -/
theorem c30rTod5_one_fixed_canonical_terminal_and_its_late_original_zero_reads_pay_the_entire_actual_inverse_clock_price
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val](D:PhysicalReferenceForOneOriginalMark R i)
    {I:Type*}(old:ActualGraphNativeLogClockCollars Q I)(idx:I)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old idx)
    (write:ℝ→↥i.val→M)(a:ℝ)(ha:U.cut≤a)
    (T:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (read:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (event:∀s>a,∀y,(N.product (0,U.chart.symm (s,y))).val=write s y)
    (germ:∀s>a,∀y,T=ᶠ[𝓝 (N.product (0,U.chart.symm (s,y))).val] U.time.t)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
       adm Qe R P i D e U.charted U.time.t write):
    OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe U.time.t write ∧
    ∀u:ℝ,∃l:ℝ,∀s≥l,∀y:↥i.val,U.chart.symm (s,y)∈U.chart.source ∧ (U.chart (U.chart.symm (s,y))).1=s ∧
       c30rTod5OriginalTrueOrbitInverseClock N (U.chart.symm (s,y))≤ -u:=by
  classical
  have cofinal:∃b,old.start idx≤b ∧ (old.above idx b:Set Q)⊆U.chart.symm '' (Ioi a×ˢ(univ:Set ↥i.val)):=by
    obtain ⟨b,hb⟩:=any_fixed_actual_normalized_end_chart_is_arbitrarily_deep_on_its_own_original_marked_log_room
      old idx U.chart U.low U.cut U.deep U.source U.target U.cofinal a
    refine ⟨max (old.start idx) b,le_max_left _ _,?_⟩
    intro q uq
    obtain ⟨src,dep⟩:=hb q uq.1 ((le_max_right _ _).trans_lt uq.2)
    exact ⟨U.chart q,⟨dep,mem_univ _⟩,U.chart.left_inv src⟩
  let V:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old idx:=
    {charted:=U.charted,manifold:=U.manifold,chart:=U.chart,low:=U.low,cut:=a,
     deep:=U.deep.trans_le ha,source:=U.source,target:=U.target,closed:=fun s h=>U.closed s (ha.trans h),
     cofinal:=cofinal,smooth:=U.smooth,time:=c30rTod5_restrictTheSamePhysicalRimClock adm U.time
       (fun _ h=>⟨h.1,ha.trans_lt h.2⟩)}
  have zero:∀s>V.cut,∀y,∃hp:write s y∈H.outside,V.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,hp⟩ ∧ V.time.t (write s y)=0:=by
    intro s h y
    let q:=U.chart.symm (s,y)
    let p:=N.product (0,q)
    have h':a<s:=h
    have w:p.val=write s y:=event s h' y
    have rr : (0,q)=(T p.val,H.actualOrbitProjection p):=(N.product.symm_apply_apply (0,q)).symm.trans (read p)
    have val:T p.val=U.time.t p.val:=(germ s h' y).eq_of_nhds
    refine ⟨w ▸ p.property,?_,?_⟩
    · change q=H.actualOrbitProjection ⟨write s y,_⟩
      have pn:p=(⟨write s y,w ▸ p.property⟩:H.actualOutsideOpen):=Subtype.ext w
      rw [←pn]
      exact congrArg Prod.snd rr
    · change U.time.t (write s y)=0
      rw [←w,←val]
      exact (congrArg Prod.fst rr).symm
  have entire:OriginalCompleteFourKindCanonicalSharpTerminalFamiliesInTheVerySameCountedWritersAndTheirActualClockZeroEvents
      adm Qe R P i D e V.time.t write:=by
    rcases strong with ⟨up,sg,p,tp,per,ch,_,κ,v,J,n,model,raw,case⟩|⟨opp,k,B,c,b,op,sub,dyn,src,case⟩
    · exact Or.inl ⟨up,sg,p,tp,per,ch,κ,v,J,n,model,raw,case⟩
    · refine Or.inr ⟨opp,k,B,c,b,op,sub,dyn,src,?_⟩
      rcases case with ⟨all,emb,native,actual⟩|⟨part,miss,actual⟩
      · exact Or.inl ⟨all,emb,native,tod5_same_marked_mixed_forget_only_explicit_motion adm Qe D.P _ U.time.t write actual⟩
      · exact Or.inr ⟨part,miss,tod5_same_marked_mixed_forget_only_explicit_motion adm Qe D.P _ U.time.t write actual⟩
  have prices:OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe U.time.t write:=by
    rcases each_real_nonextreme_member_of_the_original_canonical_Ernst_terminal_book_has_its_whole_true_saturated_inverse_clock_bound_on_that_unchanged_material_cut
      adm Qe R P i D old idx e V write zero entire with ext|normal
    · obtain ⟨up,p,ch,u,f,n,model,field⟩:=ext
      letI:ChartedSpace Ω ↥i.val:=ch
      letI:IsManifold PC ∞ ↥i.val:=model.2.1
      obtain ⟨x,hx⟩:=i.property
      letI:Nonempty ↥i.val:=⟨⟨x,(show connectedComponent x=i.val from hx) ▸ mem_connectedComponent⟩⟩
      letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
      letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
      letI:T2Space ↥i.val:=inferInstanceAs (T2Space ↥i.val)
      have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
      letI:ConnectedSpace ↥i.val:=isConnected_iff_connectedSpace.mp (hx ▸ (parts.2.1 x).2.2.1)
      letI:SecondCountableTopology ↥i.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥i.val)
      letI:MeasurableSpace ↥i.val:=borel _
      letI:BorelSpace ↥i.val:=⟨rfl⟩
      obtain ⟨A,owns,g,sg,pg,eg,A₀,ng,bal,gs,gp,pde,tuned,station,rad,W₀,Φ,readW,sm,init,ic,grp,inv,iso,per,static,motions,fly,lim,rates,clock,cut,horizon,hs,ht,hw,sharp⟩:=field
      let Γ:=fun y=>(-A₀)⁻¹*g y
      let P':ℝ×↥i.val→↥i.val:=fun z=>D.P.eval (orientedStationaryTime up z.1) z.2
      have smoothOrig:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×↥i.val=>D.P.eval v.1 v.2):=model.2.2.2.2.2.2.2.2.1
      have smT:ContMDiff RModel RModel ∞ (orientedStationaryTime up):=by
        cases up
        · exact contMDiff_id.neg
        · exact contMDiff_id
      have ps:ContMDiff (RModel.prod PC) PC ∞ P':=smoothOrig.comp ((smT.comp contMDiff_fst).prodMk contMDiff_snd)
      have p0(y:↥i.val):P' (0,y)=y:=by
        change D.P.eval (orientedStationaryTime up 0) y=y
        have ez:orientedStationaryTime up 0=0:=by cases up <;>simp [orientedStationaryTime]
        rw [ez]
        exact D.P.zero y
      obtain ⟨w,wp,actual⟩:=clock
      exact the_same_density_normalized_extreme_terminal_keeps_one_uniform_negative_inverse_square_for_its_genuine_physical_clock_on_every_deep_orbit_even_after_the_entire_canonical_Ernst_deformation
        adm Qe old idx V write zero A owns Γ gs gp pde D.P.eval up ps p0 horizon hs Φ inv cut w wp actual sharp
    · exact normal
  exact ⟨prices,c30rTod5_the_same_actual_counted_material_end_and_its_literal_clock_germ_pay_the_uniform_original_inverse_on_every_deep_normalized_orbit
    N Qe U.chart U.low a U.target T U.time.t Ts read write event germ prices⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_canonical_terminal_and_its_late_original_zero_reads_pay_the_entire_actual_inverse_clock_price
