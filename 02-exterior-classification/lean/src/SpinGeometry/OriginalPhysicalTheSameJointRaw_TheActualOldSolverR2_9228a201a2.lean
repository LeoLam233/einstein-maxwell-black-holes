import C30RSeatEndsTheBareOriginalCanonicalSpacetimeHasOneGlobalClockAndCofinalPhysicalFillingWithTheSameThreePotentialsTheActualOrdinaryAtlasAndTheFullMarkedMixedStationaryFlow
import C30RSeatEndsTheFourActualClockPacketsRetainTheirChosenOrdinaryGaussianAngularStructureAndTheLabelledAllTimePhysicalRindlerTransportOfBothMixedBranches
import C30RSeatEndsEveryTrueCountedTerminalPaysTheCompleteActualSharpMetricFamilyOfItsOwnCapAtTheSameOriginalClockAndUnchangedZeroTimeEventsInAllFourCasesR4
import C30RTod5EachActualCountedPhysicalTerminalLabelSuppliesOneLiteralClockRealCapModelAndAngularTravelPhaseWithoutReselectingItsGeometry
import C30RSeatEndsEachPhysicalLabelOfTheSameOriginalCountedSectionProducesOneSharpGlobalClockInputCarryingItsOwnTrueEinsteinMaxwellEndModelAndMatchingZeroEventsInEveryCaseR4
import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.ChartCovariance
open Tod3.StationaryTransform Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "P₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem compact_old_slab
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y] [CompactSpace Y]
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (l a b : ℝ)
    (target : e.target=Ioi l ×ˢ (univ : Set Y)) (aL : l<a) :
    IsCompact (e.source∩(fun q=>(e q).1) ⁻¹' Icc a b) := by
  let K : Set (ℝ×Y) := Icc a b ×ˢ univ
  have Kt : K⊆e.target := by
    rw [target]
    exact fun _ Z=>⟨aL.trans_le Z.1.1,mem_univ _⟩
  have same : e.source∩(fun q=>(e q).1) ⁻¹' Icc a b=e.symm '' K := by
    ext q
    constructor
    · intro Q
      exact ⟨e q,⟨Q.2,mem_univ _⟩,e.left_inv Q.1⟩
    · rintro ⟨z,Z,rfl⟩
      refine ⟨e.map_target (Kt Z),?_⟩
      change (e (e.symm z)).1∈Icc a b
      rw [e.right_inv (Kt Z)]
      exact Z.1
  rw [same]
  exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (e.symm.continuousOn.mono Kt)



/-- The raw physical labels and radius on the very log collar on which the
joint angular action and the normalized clocks are constructed. -/
def C30RTod2LiteralRawCollarsOnTheirActualClockRoster
    {H : ClassificationInput (M:=M) (S:=S)}
    (R : OriginalC30RSignedDegreeSection H)
    (D : ∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet)))
    (e : ∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥i.val)) : Prop :=
  ∃ raw : edgeComponents R.sectionSet → ℝ,
    ∀i,(C.room (some i):Set (OrbitSpace H.flow H.outside))=(e i).source ∧
      C.depth (some i)=(fun q=>(e i q).1) ∧ raw i∈Ioo (0:ℝ) (D i).a ∧
      (e i).target=Ioi (-Real.log (raw i))×ˢ(univ:Set ↥i.val) ∧
      (∀s>-Real.log (raw i),IsClosed {q|q∈(e i).source ∧ s≤(e i q).1}) ∧
      ∀s>-Real.log (raw i),∀y:↥i.val,∃r:↥(Ioo (0:ℝ) (D i).a),
        r.val=Real.exp (-s) ∧ (e i).symm (s,y)=(D i).b (r,y)

/-- All physical clock and smooth rim packets are chosen once from
one original signed-degree section, before joining their times with
the actual selected AF harmonic product. Result counts the four
real cases; it does not ask for a prechosen temporal clock. -/
theorem c30rTod2_the_exact_original_physical_clock_packets_keep_joint_angular_continuity_and_the_literal_raw_counted_collars_at_once
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel){τ:ℝ}
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ) :
    let Q:=OrbitSpace H.flow H.outside
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (C:ActualGraphNativeLogClockCollars Q (Option I))
      (e:∀i:I,OpenPartialHomeomorph Q (ℝ×↥i.val)),
      C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D C e ∧
      (∀i,ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P i (D i) (e i) ∨
        ¬∃up:Bool,∀y∈i.val,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
      (∀i:I,Continuous (fun z:ℝ×↥i.val=>(D i).P.eval z.1 z.2)) ∧
    ∃ (r:ℝ)(outer:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)),
      H.R<r ∧ outer.target=Ioi (Real.log r)×ˢ(univ:Set ActualEndUnitSphere) ∧
      (C.room none:Set Q)=outer.source ∧
      outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖} ∧
      C.depth none=(fun q=>(outer q).1) ∧ Real.log r<C.start none ∧
      (∀u:H.FarLabel,r<‖u.val‖→(outer (H.actualTailQuotient u)).1=Real.log ‖u.val‖) ∧
    ∀i:I,∃W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C (some i),∃write:ℝ→↥i.val→M,
      OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) W.time.t write ∧
      ((∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)→OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R P i (D i) (e i) W.charted W.time.t write) ∧
      C30RTod5ActualCapRecipeAtTheExactPhysicalEndOfThisRegisteredClock W write ∧
      ∀s>W.cut,∀y,∃hp:write s y∈H.outside,
        W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,hp⟩ ∧ W.time.t (write s y)=0 := by
  classical
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,old,meas,periods,D,owned,original,rates,r,rr,t,eOuter,e,
    os,ot,outerRead,each,models,sep,far,h,hR,hC,late⟩:=
    the_bare_original_marked_exterior_has_its_genuine_counted_extreme_end_models_including_the_normalized_future_clock_the_actual_static_metric_and_the_original_Faraday_field_on_the_same_cofinal_coordinate_rooms H core z₀
  let I:=edgeComponents R.sectionSet
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  letI:CompactSpace ActualEndUnitSphere:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) (1:ℝ))
  letI cp (i:I):CompactSpace ↥i.val:=by
    obtain ⟨l,cl⟩:=i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  let room : Option I→TopologicalSpace.Opens Q
    | none => ⟨eOuter.source,eOuter.open_source⟩
    | some i => ⟨(e i).source,(e i).open_source⟩
  let depth : Option I→Q→ℝ
    | none => fun q=>(eOuter q).1
    | some i => fun q=>(e i q).1
  let cc (i : I) : ℝ := -Real.log (t i)+1
  let start : Option I→ℝ
    | none => h
    | some i => cc i
  have tc (i : I) : -Real.log (t i)<cc i := lt_add_one _
  let C : ActualGraphNativeLogClockCollars Q (Option I) :=
    { room := room, depth := depth, start := start
      continuousDepth := by
        intro i
        cases i with
        | none => exact eOuter.continuousOn.fst
        | some i => exact (e i).continuousOn.fst
      separate := by
        intro i j ne
        cases i with
        | none =>
          cases j with
          | none => exact (ne rfl).elim
          | some j => exact (far j).symm
        | some i =>
          cases j with
          | none => exact far i
          | some j => exact sep (fun eq=>ne (congrArg Option.some eq))
      closedHigh := by
        intro i a A
        cases i with
        | none => exact hC a A
        | some i => exact (each i).2.2.2.1 a ((tc i).trans_le A)
      compactSlab := by
        intro i a _
        cases i with
        | none => exact compact_old_slab eOuter _ _ _ ot hR
        | some i => exact compact_old_slab (e i) _ _ _ (each i).2.2.1 (tc i)
      initialComplement := by
        have same :
            (⋃ i : Option I,(room i : Set Q)∩(depth i) ⁻¹' Ioi (start i))=
              c30rTod5ActualLogStrictDeep eOuter h ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (cc i) := by
          ext q
          constructor
          · intro z
            obtain ⟨i,Z⟩ := mem_iUnion.mp z
            cases i with
            | none => exact Or.inl Z
            | some i => exact Or.inr (mem_iUnion.mpr ⟨i,Z⟩)
          · rintro (Z|Z)
            · exact mem_iUnion.mpr ⟨none,Z⟩
            · obtain ⟨i,I⟩ := mem_iUnion.mp Z
              exact mem_iUnion.mpr ⟨some i,I⟩
        rw [same]
        exact late h le_rfl cc tc }

  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨ch,man,ord,missing⟩:=meas
  letI:ChartedSpace Ω (edgeOf R.sectionSet):=ch
  letI:IsManifold P₂ ∞ (edgeOf R.sectionSet):=man
  letI:CompactSpace (edgeOf R.sectionSet):=isCompact_iff_compactSpace.mp R.mixed.1
  letI:SecondCountableTopology (edgeOf R.sectionSet):=
    ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=edgeOf R.sectionSet)
  obtain ⟨x,xR⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  have packets:∀i:I,∃W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C (some i),∃write:ℝ→↥i.val→M,
      OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) W.time.t write ∧
      ((∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)→OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R P i (D i) (e i) W.charted W.time.t write) ∧
      C30RTod5ActualCapRecipeAtTheExactPhysicalEndOfThisRegisteredClock W write ∧
    ∀s>W.cut,∀y,∃ hp:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,hp⟩ ∧ W.time.t (write s y)=0 := by
    intro i
    letI:T2Space ↥i.val:=inferInstance
    letI:SecondCountableTopology ↥i.val:=inferInstance
    have room:(C.room (some i):Set Q)=(e i).source:=rfl
    have dep:C.depth (some i)=(fun q=>(e i q).1):=rfl
    obtain ⟨hi,es,et,ec,er⟩:=each i
    have closed(s:ℝ)(hs:-Real.log (t i)<s):IsClosed ((e i).symm '' (Ici s×ˢ(univ:Set ↥i.val))):=by
      rw [←c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse (e i) _ (by
        rw [et]
        exact fun _ z=>⟨hs.trans_le z.1,z.2⟩)]
      exact ec s hs
    obtain ⟨l,lc⟩:=i.property
    have conn:IsConnected i.val:=lc ▸ ((parts.2.1 l).2.2).1
    letI:Nonempty ↥i.val:=nonempty_subtype.mpr conn.nonempty
    exact each_true_canonical_rim_keeps_the_literal_angular_manifold_of_its_ordinary_clock_and_the_true_marked_all_time_boost_of_every_mixed_material_packet
      adm Qe qa qb qψ R P k U b B uo du ui dyn act i (D₀ i) (D i) (owned i) (periods i) ord (missing i)
      (e i) (t i) hi.1 hi.2 et closed er (models i) C (some i) room dep x xR
  have pc(i:I):Continuous (fun z:ℝ×↥i.val=>(D i).P.eval z.1 z.2):=by
    rcases models i with plain|⟨no,unchanged⟩
    · obtain ⟨up,sg,T,Tp,pt,ch,κ,u,V,N,nn,model,native,base,recut,rooms,extreme⟩:=plain
      letI:ChartedSpace Ω ↥i.val:=ch
      obtain ⟨_,_,_,_,_,_,_,_,ps,_,_,_,_,_⟩:=model
      exact ps.continuous
    · rcases owned i with ⟨up,ord',_⟩|⟨all,reg⟩|⟨hit,miss,part⟩
      · exact (no ⟨up,ord'⟩).elim
      · obtain ⟨_,_,_,eq⟩:=
          the_actual_zero_time_reference_of_a_wholly_attained_counted_component_uses_exactly_the_original_measured_angular_action_at_every_real_time
            R dyn ui act i all B (D i) reg
        have c':Continuous (fun z:ℝ×↥i.val=>P z.1 z.2.val):=
          dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        exact (c'.congr (fun z=>(eq z.1 z.2).symm)).subtype_mk (fun z=>((D i).P.eval z.1 z.2).property)
      · have incomplete:¬i.val⊆U:=by
          rintro v
          obtain ⟨z,hz,uz⟩:=miss
          exact uz (v hz)
        have same:OriginalOwnedFutureMeasuredPartialEndModel R i P k U b B (D i):=
          unchanged.symm ▸ (missing i no incomplete).1
        obtain ⟨co,T,a,κ,F,G,d,man,tp,ap,kp,rate,dp,pD,ad,fix,fr,ps,_⟩:=same
        let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨i.val,co⟩
        letI:ChartedSpace Ω ↥i.val:=inferInstanceAs (ChartedSpace Ω room)
        rw [pD]
        exact ps.continuous
  refine ⟨R,P,D,C,e,⟨t,?_⟩,(fun i=>(models i).imp id And.left),pc,
    r,eOuter,R.radius.trans rr,ot,rfl,os,rfl,hR,(fun u hu=>(outerRead u hu).1),packets⟩
  intro i
  obtain ⟨hi,_,et,ec,er⟩ := each i
  exact ⟨rfl,rfl,hi,et,ec,er⟩
theorem c30rTod2_the_bare_original_matched_clock_retains_the_full_same_raw_material_collars_before_selecting_any_old_physical_cap
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃ Q₀:ActualNormalizedErnstPotentials H,∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      adm.orientation=Q₀.o ∧ adm.electric=Q₀.a ∧ adm.magnetic=Q₀.b ∧ adm.twist=Q₀.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    let ZΘ(i:I):=↥i.val
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
      (e:∀i:I,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ZΘ i))
      (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=ZΘ i) old (some i))
      (J₀:∀i:I,ℝ→ZΘ i→M),
      C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧
      (∀i,Continuous (fun z:ℝ×ZΘ i=>(D i).P.eval z.1 z.2)) ∧
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Q₀ R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀:=by
  classical
  obtain ⟨Q₀,adm,oe,ae,be,te,lip,d0⟩:=
    the_bare_original_input_produces_one_canonical_Ernst_and_one_actual_ADM_receipt_writing_the_same_three_original_fields_and_clock H τ
  obtain ⟨R,P,D,old,e,raw,models,pc,r,outer,r0,ot,os,source,depth,start,rad,packets⟩:=
    c30rTod2_the_exact_original_physical_clock_packets_keep_joint_angular_continuity_and_the_literal_raw_counted_collars_at_once
      H core z₀ adm Q₀ ae be te
  let I:=edgeComponents R.sectionSet
  let ZΘ(i:I):=↥i.val
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  letI cp(i:I):CompactSpace (ZΘ i):=by
    obtain ⟨l,cl⟩:=i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  choose W write physical sharpen recipes literal using packets
  have zero:C30RTod5ExactWrittenClockZeroEvents adm W write:=literal
  have matched:=c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock_and_retains_the_true_cartesian_outer_domain
    adm old r r0 outer ot os source depth start rad W write zero
  have fill:=every_original_inner_end_of_the_same_global_retained_physical_clock_has_all_of_its_own_angular_mod_two_cycles_filled_without_rechoosing_the_marked_section adm W write matched
  refine ⟨Q₀,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,W,write,raw,pc,physical,?_,zero,matched⟩
  intro i
  obtain ⟨x,hx⟩:=i.property
  let base:↥i.val:=⟨x,(show connectedComponent x=i.val from hx) ▸ mem_connectedComponent⟩
  exact sharpen i (fill i base)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_exact_original_physical_clock_packets_keep_joint_angular_continuity_and_the_literal_raw_counted_collars_at_once
#print axioms EMClassification.Tod4.c30rTod2_the_bare_original_matched_clock_retains_the_full_same_raw_material_collars_before_selecting_any_old_physical_cap
