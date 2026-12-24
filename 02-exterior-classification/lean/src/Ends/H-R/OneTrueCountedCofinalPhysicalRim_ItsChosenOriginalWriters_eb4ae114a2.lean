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



/-- All physical clock and smooth rim packets are chosen once from
one original signed-degree section, before joining their times with
the actual selected AF harmonic product. Result counts the four
real cases; it does not ask for a prechosen temporal clock. -/
theorem the_single_original_counted_roster_retains_the_actual_atlas_of_its_ordinary_material_clock_and_the_true_all_time_motion_of_its_mixed_physical_rims
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel){τ:ℝ}
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ) :
    let Q:=OrbitSpace H.flow H.outside
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (C:ActualGraphNativeLogClockCollars Q (Option I))
      (e:∀i:I,OpenPartialHomeomorph Q (ℝ×↥i.val)),
      (∀i,ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P i (D i) (e i) ∨
        ¬∃up:Bool,∀y∈i.val,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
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
  exact ⟨R,P,D,C,e,(fun i=>(models i).imp id And.left),
    r,eOuter,R.radius.trans rr,ot,rfl,os,rfl,hR,(fun u hu=>(outerRead u hu).1),packets⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_single_original_counted_roster_retains_the_actual_atlas_of_its_ordinary_material_clock_and_the_true_all_time_motion_of_its_mixed_physical_rims