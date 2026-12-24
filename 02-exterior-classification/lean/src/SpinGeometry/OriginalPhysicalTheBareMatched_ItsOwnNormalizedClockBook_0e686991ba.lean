import C30RTod5TheBareOriginalExteriorOwnsItsActualGlobalTemporalProductAndBothFieldsInTheVerySameFourPhysicalRimPacketsR8
import C30RSeatEndsEachPhysicalLabelOfTheSameOriginalCountedSectionProducesOneSharpGlobalClockInputCarryingItsOwnTrueEinsteinMaxwellEndModelAndMatchingZeroEventsInEveryCaseR4
import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.ChartCovariance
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



/-! A field that is natural to erase in the time-gluing theorem is needed
in the positive-mass and static rigidity arguments: the original
counted material inverse, with its own real radial coordinate. Retain
it at the physical packet construction, alongside the normalized
clock and its own unchanged ADM end. -/
theorem the_bare_original_matched_exterior_keeps_its_true_raw_material_inverse_and_the_two_actual_log_readings_on_the_very_same_fully_normalized_clock_roster
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    let Q:=OrbitSpace H.flow H.outside
    ∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (C:ActualGraphNativeLogClockCollars Q (Option I))
      (e:∀i:I,OpenPartialHomeomorph Q (ℝ×↥i.val))
      (raw : I→ℝ),
      (∀i,(C.room (some i):Set Q)=(e i).source ∧ C.depth (some i)=(fun q=>(e i q).1) ∧
        raw i∈Ioo (0:ℝ) (D i).a ∧ (e i).target=Ioi (-Real.log (raw i))×ˢ(univ:Set ↥i.val) ∧
        (∀s>-Real.log (raw i),IsClosed {q|q∈(e i).source ∧ s≤(e i q).1}) ∧
        ∀s>-Real.log (raw i),∀y:↥i.val,∃r:↥(Ioo (0:ℝ) (D i).a),
          r.val=Real.exp (-s) ∧ (e i).symm (s,y)=(D i).b (r,y)) ∧
      (∀i,ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P i (D i) (e i) ∨
        ¬∃up:Bool,∀y∈i.val,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
    ∃ (W:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C (some i))
      (J₀:∀i:I,ℝ→↥i.val→M),
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (W i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm W J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm W J₀ := by
  classical
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨adm,lip,zero⟩:=actual_original_input_produces_one_ADM_twist_product_receipt_with_solved_small_shear H τ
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
  obtain ⟨x,xR⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  have packets:∀i:I,∃W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C (some i),∃write:ℝ→↥i.val→M,
      OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) W.time.t write ∧
    ∀s>W.cut,∀y,∃ hp:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,hp⟩ ∧ W.time.t (write s y)=0 := by
    intro i
    letI:T2Space ↥i.val:=inferInstance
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
    exact each_original_degree_counted_end_produces_one_stationary_rim_complete_with_its_actual_genuine_end_fields_the_same_clock_and_every_true_zero_event_without_any_other_choice
      adm R P k U b B uo du ui dyn act i (D₀ i) (D i) (owned i) (periods i) ord (missing i)
      (e i) (t i) hi.1 hi.2 et closed er (models i) C (some i) room dep x xR
  choose W J₀ fields zeros using packets
  have zeroEvents : C30RTod5ExactWrittenClockZeroEvents adm W J₀ := zeros
  have matched : C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm W J₀ :=
    c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock_and_retains_the_true_cartesian_outer_domain
      adm C r (R.radius.trans rr) eOuter ot rfl os rfl hR (fun u hu=>(outerRead u hu).1) W J₀ zeroEvents
  refine ⟨adm,lip,zero,R,P,D,C,e,t,?_,(fun i=>(models i).imp id And.left),W,J₀,fields,zeroEvents,matched⟩
  intro i
  obtain ⟨hi,_,et,ec,er⟩ := each i
  exact ⟨rfl,rfl,hi,et,ec,er⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_bare_original_matched_exterior_keeps_its_true_raw_material_inverse_and_the_two_actual_log_readings_on_the_very_same_fully_normalized_clock_roster
