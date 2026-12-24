import C30RSeatEndsTheVerySameCanonicalFamiliesOfBothActualMixedTerminalWritersRetainTheirExactOriginalMarkedAngularTransportAtEveryRealTimeBetweenTwoPositiveNormalEvents
import C30RTod5TheTwoActualMixedPhysicalClockPacketsContinueTheirOriginalAngularScreenAndStationaryDriftIntoTheSameTrueRindlerCapWithoutAnyNewChoiceOfZeroRimR3
import C30RSeatEndsTheBothPhysicallySelectedMixedEndWritersCarryOneCanonicalSharpMetricFamilyAtEveryTimeTogetherWithTheIdenticalFieldsClockAndZeroCutR2
import C30RTod5BothCountedMixedTypesSupplyTheirOwnIntrinsicRindlerCapDataAtTheirVerySameActualTemporalZeroSectionR2
import C30RTod5TheTwoNativeCapSpeedsOfARealExtremeEndUseTheirSingleActualAngularPhaseWithoutChangingEitherGeneratorR2
import C30RSeatEndsTheTwoGenuineKindsOfCountedMixedEndAttachTheirOriginalMetricAndFaradayModelsToTheSameTerminalTimeAndTheEntireCutUsedByTheGlobalClockR2
import C30RTod5TheWhollyAttainedOriginalCountedMixedEndMakesItsOneTrueSmoothDiagonalClockPacketUsingOnePhysicalOriginModelR3
import C30RTod5TheSamePartlyMissingInnerEndOwnsItsTrueSmoothDiagonalClockAndCompactCutPacketWithoutAddingItsMissingCornerR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "N₄" => (ModelWithCorners.prod I₂ I₂)
local notation "I₃" => (ModelWithCorners.prod RModel I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_wholly_attained_end_preserves_its_actual_marked_all_real_time_boost_inside_its_same_full_sharp_metric_and_named_cap_on_the_original_cut
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    {ι:Type*}(book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) ι)(i:ι)
    (R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖)
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][Nonempty ↥c.val][T2Space ↥c.val]
    (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
    (emb:IsOpenEmbedding φ)(kc:IsCompact (range φ))(kn:IsConnected (range φ))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
    (T:ℝ)(Tp:0<T)(period:∀y,D.P.eval T y=y)
    (pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (room:(book.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:book.depth i=fun q=>(e q).1)
    (b:ℝ)(bp:0<b)(ba:b<D.a)
    (et:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (closed:∀s> -Real.log b,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
    (read:∀s> -Real.log b,∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    ∃ packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) book i,
    ∃h w:H.originalPhysicalSeparatedDoubleSurface→ℝ,
      let cut:=fun (s:ℝ)(y:↥c.val)=>actualWhollyAttainedNormalizedCornerEvent B h w (φ y) (Real.exp (-s)) (Real.exp (-s))
      OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut H D.P
        (fun y:↥c.val=>(⟨φ y,mem_range_self y⟩:Set.range φ)) packet.time.t cut ∧
      OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe D.P
        (fun y:↥c.val=>(⟨φ y,mem_range_self y⟩:Set.range φ)) packet.time.t cut ∧
      C30RTod5ActualCapRecipeAtTheExactPhysicalEndOfThisRegisteredClock packet cut ∧
      (∀W:Set ℝ,packet.chart.symm '' (W×ˢ(univ:Set ↥c.val))=e.symm '' (W×ˢ(univ:Set ↥c.val))) ∧
      ∀s>packet.cut,∀y,∃hp:cut s y∈H.outside,packet.chart.symm (s,y)=H.actualOrbitProjection ⟨cut s y,hp⟩ ∧ packet.time.t (cut s y)=0:=by
  classical
  obtain ⟨packet,ch,h,w,κ,t,ρ,η,man,kp,ep,ct,depthRead,slices,eqY,physical,move,hit,axes,event⟩:=
    the_same_fully_attained_counted_component_supplies_one_smooth_true_diagonal_rim_packet_with_the_actual_original_time_zero_and_radius
      adm book i R x xR c φ emb kc kn B D reg T Tp period pc e room depth b bp ba et closed read
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
  letI:ChartedSpace Ω X:=ch
  letI:IsManifold I₂ ∞ X:=man
  letI:CompactSpace ↥K:=isCompact_iff_compactSpace.mp kc
  let mark:↥c.val≃ₜ↥K:=emb.isEmbedding.toHomeomorph
  let G (a b:ℝ)(y:↥c.val):M:=actualWhollyAttainedNormalizedCornerEvent B h w (φ y) a b
  let q (m:↥K):M:=m.val.val.point
  let ko (m:↥K):SpaceTimeModel:=Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
  let ni (m:↥K):SpaceTimeModel:=Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
  let Y (z:Ω×↥K):M:=H.actualExpBase (originalCornerNormalPhase q ko ni z.2 z.1.1 z.1.2)
  refine ⟨packet,h,w,?_,?_,?_,slices,?_⟩
  · rw [ct]
    exact the_one_fully_attained_counted_terminal_clock_packet_keeps_its_own_true_rindler_fields_and_the_actual_same_physical_zero_cut H mark D.P κ T η kp Tp ep hit G Y q ko ni t ρ physical move eqY axes
  · rw [ct]
    exact the_wholly_attained_original_canonical_terminal_keeps_the_same_marked_angular_boost_at_every_real_time_with_its_true_unchanged_zero_section H adm Qe qa qb qψ mark D.P pc κ T η kp Tp ep hit G Y q ko ni t ρ physical move eqY axes
  · refine ⟨κ,kp.le,?_⟩
    intro N l L Nread
    letI:ChartedSpace Ω ↥c.val:=packet.charted
    obtain ⟨_,_,_,fields⟩:=
      the_normalized_full_counting_wedge_with_its_actual_continuous_phase_and_the_same_whole_clock_owns_the_true_finite_all_order_rindler_atlas
        H mark mark.surjective D.P κ T η kp Tp ep hit G Y q ko ni (fun A B ap bp lr y=>(physical A B ap bp lr y).1) move eqY axes
    have Nread'(s:ℝ)(sl:l<s)(y:↥c.val):
        (N.product (0,packet.chart.symm (s,y))).val=Y ((Real.exp (-s),Real.exp (-s)),mark y):=
      (Nread s sl y).trans (eqY _ _ _).symm
    have flight(r:ℝ)(rr:r∈Ioo (0:ℝ) η)(t':ℝ)(y:↥c.val)
        (_:(r*Real.exp (κ*t'),r*Real.exp (-(κ*t')))∈truePositiveNormalSquare η):
        H.flow.eval t' (Y ((r,r),mark y))=
          Y ((r*Real.exp (κ*t'),r*Real.exp (-(κ*t'))),mark (D.P.eval t' y)):=by
      have R:Real.sqrt (r*r)<η:=by rw [←sq,Real.sqrt_sq rr.1.le];exact rr.2
      calc
        _=H.flow.eval t' (G r r y):=congrArg (H.flow.eval t') (eqY r r y)
        _=G (Real.exp (κ*t')*r) (Real.exp (-(κ*t'))*r) (D.P.eval t' y):=
          move t' y r r (physical r r rr.1 rr.1 R y).1
        _=Y ((Real.exp (κ*t')*r,Real.exp (-(κ*t'))*r),mark (D.P.eval t' y)):=
          (eqY (Real.exp (κ*t')*r) (Real.exp (-(κ*t'))*r) (D.P.eval t' y)).symm
        _=_:=congrArg (fun p:ℝ×ℝ=>Y (p,mark (D.P.eval t' y)))
          (Prod.ext (mul_comm (Real.exp (κ*t')) r) (mul_comm (Real.exp (-(κ*t'))) r))
    obtain ⟨A,Fcap,readI,gram,ps⟩:=
      c30rTod5_the_original_mixed_terminal_packet_produces_its_actual_positive_screen_and_its_actual_single_stationary_cap_drift
        adm N packet l L mark Y κ η ep fields Nread' D.P pc flight
    exact ⟨Fcap,⟨C30RTod5ActualCommonCapAngularPhase.fromOneOriginalAction Fcap D.P ps 1
      (fun y=>by rw [one_smul]; exact (readI y).2.1) (fun y=>(readI y).2.2)⟩⟩
  · intro s hs y
    obtain ⟨hp,hq,h0,_⟩:=event s hs y
    exact ⟨hp,hq,h0⟩

theorem the_partly_missing_end_preserves_its_actual_marked_all_real_time_boost_inside_its_same_full_sharp_metric_and_named_cap_on_the_original_cut
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H) (c:edgeComponents R.sectionSet)
    [CompactSpace ↥c.val][Nonempty ↥c.val]
    [ChartedSpace Ω (edgeOf R.sectionSet)][IsManifold I₂ ∞ (edgeOf R.sectionSet)]
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet) (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b₀:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c)
    (model:OriginalOwnedFutureMeasuredPartialEndModel R c P k U b₀ B D)
    (mid:C30RTod5ActualMeasuredPartialMiddleTag R c U b₀)
    (ord:∀y:edgeOf R.sectionSet,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y)
    {ι:Type*}(C₀:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) ι)(i:ι)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (room:(C₀.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:C₀.depth i=fun q=>(e q).1)
    (b:ℝ)(bp:0<b)(ba:b<D.a)
    (tar:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (closed:∀s> -Real.log b,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
    (read:∀s,-Real.log b<s→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    ∃ packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) C₀ i,
    ∃G:Ω×↥c.val→M,
      let cut:=fun (s:ℝ)(y:↥c.val)=>G ((Real.exp (-s),Real.exp (-s)),y)
      OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut H D.P id packet.time.t cut ∧
      OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe D.P id packet.time.t cut ∧
      C30RTod5ActualCapRecipeAtTheExactPhysicalEndOfThisRegisteredClock packet cut ∧
      (∀W:Set ℝ,packet.chart.symm '' (W×ˢ(univ:Set ↥c.val))=e.symm '' (W×ˢ(univ:Set ↥c.val))) ∧
      ∀s>packet.cut,∀y,∃hp:cut s y∈H.outside,packet.chart.symm (s,y)=H.actualOrbitProjection ⟨cut s y,hp⟩ ∧ packet.time.t (cut s y)=0:=by
  classical
  obtain ⟨packet,⟨co,ceq⟩,κ,T,a,d,η,G,X,t,ρ,kp,tp,gt,rate,dp,ep,ed,ct,period,ax,pack,pos,physical,flow,depthRead,slices,event⟩:=
    c30rTod5_the_same_partly_missing_original_counted_end_has_one_smooth_diagonal_packet_and_the_true_original_clock_zero
      adm R c P k U b₀ B D model mid ord C₀ i e room depth b bp ba tar closed read
  let dom:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
  let native:ChartedSpace Ω ↥c.val:=inferInstanceAs (ChartedSpace Ω dom)
  have xc:packet.charted=native:=ceq
  let Read (jch:ChartedSpace Ω ↥c.val):Prop:=
    letI:ChartedSpace Ω ↥c.val:=jch
    OriginalMeasuredPartialSectorReaders R c P k U b₀ B T a D.P G
  have x0:Read packet.charted:=pack
  have pack':Read native:=(congrArg Read xc).mp x0
  letI:ChartedSpace Ω ↥c.val:=native
  have man:IsManifold I₂ ∞ ↥c.val:=inferInstanceAs (IsManifold I₂ ∞ dom)
  have pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨co',T',a',κ',F',G',d',_,_,_,_,_,_,pEq,_,_,_,sm,_⟩:=model
    rw [pEq]
    exact sm.continuous
  refine ⟨packet,G,?_,?_,?_,slices,?_⟩
  · rw [ct]
    exact the_one_partly_missing_counted_terminal_clock_packet_keeps_its_actual_two_arm_and_middle_rindler_fields_on_the_very_same_zero_cut R P k U b₀ B c D mid ord co κ T a d η G kp tp gt ep ed rate ax X t ρ period pos physical flow man pack'
  · rw [ct]
    exact the_partly_missing_original_canonical_terminal_keeps_the_same_marked_two_normal_transport_at_every_real_time_without_a_missing_corner_event adm Qe qa qb qψ R P k U b₀ B c D pc mid ord co κ T a d η G kp tp gt ep ed rate ax X t ρ period pos physical flow man pack'
  · refine ⟨κ,kp.le,?_⟩
    intro N l L Nread
    have Nread'(s:ℝ)(sl:l<s)(y:↥c.val):
        (N.product (0,packet.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),(Homeomorph.refl ↥c.val) y):=Nread s sl y
    obtain ⟨rate',inside,move⟩:=
      the_actual_positive_pairs_of_a_balanced_stationary_terminal_clock_recover_the_period_boost_of_its_same_zero_time_diagonal
        H D.P κ T a d η G X kp tp gt rate ep ed period pos (fun A B ap bp sr y=>(physical A B ap bp sr y).1) flow
    obtain ⟨fields,_⟩:=
      the_fixed_measured_material_writer_of_this_partly_missing_counted_end_pays_both_original_fields_at_every_sharp_rindler_order_and_its_uniform_timelike_and_spacelike_geometry_on_the_same_full_angle
        R P k U b₀ B c D mid ord co κ T a η G kp gt ep rate ax inside move man pack'
    have flights(r:ℝ)(rr:r∈Ioo (0:ℝ) η)(t':ℝ)(y:↥c.val)
        (S:(r*Real.exp (κ*t'),r*Real.exp (-(κ*t')))∈truePositiveNormalSquare η):
        H.flow.eval t' (G ((r,r),y))=G ((r*Real.exp (κ*t'),r*Real.exp (-(κ*t'))),D.P.eval t' y):=by
      have SD:(r*Real.exp (κ*t'),r*Real.exp (-(κ*t')))∈truePositiveNormalSquare d:=
        ⟨⟨S.1.1,S.1.2.trans ed⟩,⟨S.2.1,S.2.2.trans ed⟩⟩
      have inv:D.P.eval (-t') (D.P.eval t' y)=y:=by
        rw [←D.P.add,neg_add_cancel,D.P.zero]
      rw [←pos _ _ SD,flow r rr.1 t' (D.P.eval t' y),inv]
    letI:ChartedSpace Ω ↥c.val:=packet.charted
    obtain ⟨A,Fcap,readI,gram,ps⟩:=
      c30rTod5_the_original_mixed_terminal_packet_produces_its_actual_positive_screen_and_its_actual_single_stationary_cap_drift
        adm N packet l L (Homeomorph.refl ↥c.val) G κ η ep fields Nread' D.P pc flights
    exact ⟨Fcap,⟨C30RTod5ActualCommonCapAngularPhase.fromOneOriginalAction Fcap D.P ps 1
      (fun y=>by rw [one_smul]; exact (readI y).2.1) (fun y=>(readI y).2.2)⟩⟩
  · intro s hs y
    obtain ⟨hp,hq,h0,_⟩:=event s hs y
    exact ⟨hp,hq,h0⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_wholly_attained_end_preserves_its_actual_marked_all_real_time_boost_inside_its_same_full_sharp_metric_and_named_cap_on_the_original_cut
#print axioms EMClassification.C30RSeatEnds.the_partly_missing_end_preserves_its_actual_marked_all_real_time_boost_inside_its_same_full_sharp_metric_and_named_cap_on_the_original_cut