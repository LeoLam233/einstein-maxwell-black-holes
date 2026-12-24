import C30RTod5TheSameUnitCountedPhysicalEndRosterSuppliesOneOuterLogAllInnerLogsAndEveryLateCompactCutR4
import TOD4_TOD5_GRAPH_ACTUAL_THE_NATIVE_MARKED_LOG_RADIUS_COLLARS_LEAVE_ONE_COMPACT_CORE_AND_EXACT_OPEN_INITIAL_AND_FINAL_SWITCHING_WINDOWS_R4

namespace EMClassification.Tod4
open Set Filter Function Metric Topology C30RSeatEnds
open Tod3.SpinObstruction
open scoped Topology Manifold ContDiff
noncomputable section

private theorem c30rTod5_the_compact_real_log_slab_uses_its_own_open_product_inverse
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y] [CompactSpace Y]
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (lo a b : ℝ)
    (target : e.target=Ioi lo ×ˢ (univ : Set Y)) (al : lo<a) :
    IsCompact (e.source∩(fun q=>(e q).1) ⁻¹' Icc a b) := by
  let B : Set (ℝ×Y) := Icc a b ×ˢ univ
  have fit : B⊆e.target := by
    rw [target]
    exact fun v V=>⟨al.trans_le V.1.1,mem_univ _⟩
  have eq : e.source∩(fun q=>(e q).1) ⁻¹' Icc a b=e.symm '' B := by
    ext x
    constructor
    · intro X
      exact ⟨e x,⟨X.2,mem_univ _⟩,e.left_inv X.1⟩
    · rintro ⟨v,V,rfl⟩
      refine ⟨e.map_target (fit V),?_⟩
      change (e (e.symm v)).1∈Icc a b
      rw [e.right_inv (fit V)]
      exact V.1
  rw [eq]
  exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (e.symm.continuousOn.mono fit)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The two switches of the actual stationary time use the collars
of the physical end count. The initial annuli are compact in those
same open inverses, and the core is the actual closed complement of
strict deeper tails; neither compactness is an extra clock input. -/
theorem c30rTod5_the_same_unit_counted_original_end_book_constructs_the_native_log_clock_cover_with_its_true_radial_readings
    {H : ClassificationInput (M:=M) (S:=S)} (R : OriginalC30RSignedDegreeSection H)
    (onto : Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (D : ∀ i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (v : ∀ i,↥(Ioo (0:ℝ) (D i).a)) (usable : ∀ i,(v i).val<(D i).use)
    (K : Set (OrbitSpace H.flow H.outside)) (compact : IsCompact K)
    (unique :
      let remote := (Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∀ q,q∉K→q∉H.actualOrbitProjection '' remote→
        Subsingleton ((i:edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q)) :
    let Q := OrbitSpace H.flow H.outside
    let I := edgeComponents R.sectionSet
    ∃ (r : ℝ) (t : I→ℝ) (eOuter : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (e : ∀ i:I,OpenPartialHomeomorph Q (ℝ×↥i.val)) (C : ActualGraphNativeLogClockCollars Q (Option I)),
      R.R<r ∧ eOuter.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖} ∧
      eOuter.target=Ioi (Real.log r)×ˢ(univ : Set ActualEndUnitSphere) ∧
      Real.log r<C.start none ∧
      (C.room none : Set Q)=eOuter.source ∧ C.depth none=(fun q=>(eOuter q).1) ∧
      (∀ u:H.FarLabel,r<‖u.val‖→C.depth none (H.actualTailQuotient u)=Real.log ‖u.val‖ ∧
        (eOuter (H.actualTailQuotient u)).2.val=‖u.val‖⁻¹ • u.val) ∧
      ∀ i:I, (C.room (some i) : Set Q)=(D i).b '' {z | z.1.val<t i} ∧
        C.depth (some i)=(fun q=>(e i q).1) ∧
        (e i).target=Ioi (-Real.log (t i))×ˢ(univ : Set ↥i.val) ∧
        -Real.log (t i)<C.start (some i) ∧
        ∀ a, -Real.log (t i)<a → ∀ y:↥i.val,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-a) ∧ (e i).symm (a,y)=(D i).b (z,y) := by
  classical
  intro Q I
  obtain ⟨r,hr,t,eOuter,e,os,ot,outerRead,each,sep,far,b,hb,outerClosed,late⟩ :=
    c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core
      R onto D v usable K compact unique
  have parts := H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI : CompactSpace ActualEndUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) (1:ℝ))
  letI cp (i : I) : CompactSpace ↥i.val := by
    obtain ⟨l,cl⟩ := i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  let room : Option I→TopologicalSpace.Opens Q
    | none => ⟨eOuter.source,eOuter.open_source⟩
    | some i => ⟨(e i).source,(e i).open_source⟩
  let depth : Option I→Q→ℝ
    | none => fun q=>(eOuter q).1
    | some i => fun q=>(e i q).1
  let c (i : I) : ℝ := -Real.log (t i)+1
  let start : Option I→ℝ
    | none => b
    | some i => c i
  have tc (i : I) : -Real.log (t i)<c i := lt_add_one _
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
        | none => exact outerClosed a A
        | some i => exact (each i).2.2.2.1 a ((tc i).trans_le A)
      compactSlab := by
        intro i a _
        cases i with
        | none => exact c30rTod5_the_compact_real_log_slab_uses_its_own_open_product_inverse eOuter _ _ _ ot hb
        | some i =>
          exact c30rTod5_the_compact_real_log_slab_uses_its_own_open_product_inverse (e i) _ _ _ (each i).2.2.1 (tc i)
      initialComplement := by
        have cover :
            (⋃ i : Option I,(room i : Set Q)∩(depth i) ⁻¹' Ioi (start i))=
              c30rTod5ActualLogStrictDeep eOuter b ∪ (⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i)) := by
          ext q
          constructor
          · intro z
            obtain ⟨i,hi⟩ := mem_iUnion.mp z
            cases i with
            | none => exact Or.inl hi
            | some i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
          · rintro (hi|hi)
            · exact mem_iUnion.mpr ⟨none,hi⟩
            · obtain ⟨i,hi⟩ := mem_iUnion.mp hi
              exact mem_iUnion.mpr ⟨some i,hi⟩
        rw [cover]
        exact late b le_rfl c tc }
  exact ⟨r,t,eOuter,e,C,hr,os,ot,hb,rfl,rfl,outerRead,
    fun i=>⟨(each i).2.1,rfl,(each i).2.2.1,tc i,(each i).2.2.2.2⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_unit_counted_original_end_book_constructs_the_native_log_clock_cover_with_its_true_radial_readings
