import C30RTod5TheBareOriginalExteriorHasOneActualNonnegativeNormalizedEndRosterAndKeepsEveryGenuineMixedReferenceR2
import C30RTod5TheGenuineWholePhysicalLogEndBookSuppliesItsOwnNativeStationaryClockWindowsR4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric C30RSeatEnds WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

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

/-- The matched temporal clock and the cofinal physical fillings use
the very same open log charts and the very same thresholds on the same
counted reference. No two independent choices of the angular carrier,
its radial inverse, or the annular overlap need to be identified later. -/
theorem c30rTod5_the_normalized_end_book_for_clock_and_fills_has_the_same_actual_return_on_each_mixed_or_ordinary_angle_without_rechoosing_the_section
    (H : ClassificationInput (M:=M) (S:=S)) (core : H.OriginalMarkedCofinalCore) (z₀ : H.FarLabel) :
    ∃ R : OriginalC30RSignedDegreeSection H,
      (∀ q : OrbitSpace H.flow H.outside,∃ z : R.sectionSet,H.actualOrbitProjection z.val=q) ∧
    let E := edgeOf R.sectionSet
    let X := H.originalPhysicalSeparatedDoubleSurface
    ∃ (P : ℝ→E→E) (k : E→Bool×(M×SpaceTimeModel)) (U : Set E) (b : U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀ s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
      (∀ x : U,∀ m : X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
      (∀ u : U,∀ s,∀ z : U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u)) ∧
    ∃ (B : (m:X)→H.ActualDoubleAxisMark m.val)
      (D₀ D : ∀ i : edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i),
      (∀ i,OriginalConcreteSourceOfItsMarkedComponent R P U b B i (D₀ i)) ∧
      (∀ i,OriginalConcreteSourceOfItsMarkedComponent R P U b B i (D i)) ∧
      (∀ i,NonnegativeNormalizedPhysicalPriceOfTheActualCountedOrdinaryBranch R P i (D i) ∨
        ((¬∃up:Bool,∀l∈i.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧ D i=D₀ i)) ∧
      (∀ c:edgeComponents R.sectionSet,∃p>0,∀y∈c.val,P p y=y) ∧
    let Q := OrbitSpace H.flow H.outside
    let I := edgeComponents R.sectionSet
    ∃ (r : ℝ) (t : I→ℝ) (eOuter : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (e : ∀ i : I,OpenPartialHomeomorph Q (ℝ×↥i.val))
      (C : ActualGraphNativeLogClockCollars Q (Option I)),
      R.R<r ∧ eOuter.source=H.actualTailQuotient '' {u : H.FarLabel|r<‖u.val‖} ∧
      eOuter.target=Ioi (Real.log r)×ˢ(univ : Set ActualEndUnitSphere) ∧
      Real.log r<C.start none ∧ (C.room none : Set Q)=eOuter.source ∧
      C.depth none=(fun q=>(eOuter q).1) ∧
      (∀ u:H.FarLabel,r<‖u.val‖→
        C.depth none (H.actualTailQuotient u)=Real.log ‖u.val‖ ∧
        (eOuter (H.actualTailQuotient u)).2.val=‖u.val‖⁻¹ • u.val) ∧
      (∀ i,t i∈Ioo (0:ℝ) (D i).a ∧
        (C.room (some i) : Set Q)=(e i).source ∧
        (e i).source=(D i).b '' {z|z.1.val<t i} ∧
        C.depth (some i)=(fun q=>(e i q).1) ∧
        (e i).target=Ioi (-Real.log (t i))×ˢ(univ : Set ↥i.val) ∧
        -Real.log (t i)<C.start (some i) ∧
        ∀ a, -Real.log (t i)<a→∀ y:↥i.val,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-a) ∧ (e i).symm (a,y)=(D i).b (z,y)) ∧
      ∀ a≥C.start none,∀ c : I→ℝ,(∀ i,-Real.log (t i)<c i)→
        IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ := by
  classical
  obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,old,periods,D,owned,model,r,hr,t,eOuter,e,os,ot,outerRead,each,sep,far,h,hR,hC,late⟩ :=
    c30rTod5_the_one_original_end_roster_keeps_its_actual_positive_mixed_returns_and_nonnegative_ordinary_normalizations_together H core z₀
  let Q := OrbitSpace H.flow H.outside
  let I := edgeComponents R.sectionSet
  have parts := H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI : CompactSpace ActualEndUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) (1:ℝ))
  letI cp (i : I) : CompactSpace ↥i.val := by
    obtain ⟨l,lc⟩ := i.property
    exact isCompact_iff_compactSpace.mp (lc ▸ (parts.2.1 l).2.1)
  let room : Option I→TopologicalSpace.Opens Q
    | none => ⟨eOuter.source,eOuter.open_source⟩
    | some i => ⟨(e i).source,(e i).open_source⟩
  let depth : Option I→Q→ℝ
    | none => fun q=>(eOuter q).1
    | some i => fun q=>(e i q).1
  let c (i : I) : ℝ := -Real.log (t i)+1
  let start : Option I→ℝ
    | none => h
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
              c30rTod5ActualLogStrictDeep eOuter h ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i) := by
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
        exact late h le_rfl c tc }
  refine ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,D,old,owned,model,periods,r,t,eOuter,e,C,hr,os,ot,hR,rfl,rfl,outerRead,?_,late⟩
  intro i
  exact ⟨(each i).1,rfl,(each i).2.1,rfl,(each i).2.2.1,tc i,(each i).2.2.2.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_normalized_end_book_for_clock_and_fills_has_the_same_actual_return_on_each_mixed_or_ordinary_angle_without_rechoosing_the_section