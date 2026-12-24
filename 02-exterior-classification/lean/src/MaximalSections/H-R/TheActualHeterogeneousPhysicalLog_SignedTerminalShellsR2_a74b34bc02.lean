import C30RTod5TheGenuineWholePhysicalLogEndBookSuppliesItsOwnNativeStationaryClockWindowsR4
import C30RTod5TheSameActualLogChartsAndTheirGenuineAngularCoordinatesSupplyAllPhysicalFillingTransitionsR2
import C30RTod5TheSameAmbientCutAtlasKeepsEveryWholeTerminalSourceForItsPhysicalShellRosterR7
import C30RTod5TheCanonicalOriginalOrbitCoreChartsSupplyTheirExactNativeFillingEntriesR3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section

/-- The same true log products used for the clock also give the
signed radial gap, compact connected cut, shell roster and whole
terminal angle domains for the filling. Smooth log and angular
readers are enough: all pairwise compatibility, exact core charts
and actual shell chart coverage are produced, not separately
supplied. The first copy still writes the literal old orbit chart. -/
theorem c30rTod5_the_same_actual_clock_book_in_its_own_heterogeneous_angular_models_builds_every_native_signed_cut_and_terminal_room
    {Q I E : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [PreconnectedSpace Q] [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
    [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y W : I → Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,CompactSpace (Y i)]
    [∀ i,NormedAddCommGroup (W i)] [∀ i,NormedSpace ℝ (W i)]
    [∀ i,ChartedSpace (W i) (Y i)] {J : I → Type*}
    (C : ActualGraphNativeLogClockCollars Q I)
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (a c : I→ℝ)
    (rooms : ∀ i,(C.room i : Set Q)=(e i).source)
    (depths : ∀ i,C.depth i=(fun q=>(e i q).1))
    (ab : ∀ i,a i<C.start i) (bc : ∀ i,C.start i<c i)
    (target : ∀ i,(e i).target=Ioi (a i)×ˢ(univ : Set (Y i)))
    (outer : I→Bool) (θ : ∀ i,J i→OpenPartialHomeomorph (Y i) E)
    (θcov : ∀ i y,∃ j,y∈(θ i j).source)
    (eS : ∀ i,ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,W i))) ∞ (e i) (e i).source)
    (eI : ∀ i,ContMDiffOn (RModel.prod (𝓘(ℝ,W i))) CutModel ∞ (e i).symm (e i).target)
    (θS : ∀ i j,ContMDiffOn (𝓘(ℝ,W i)) (𝓘(ℝ,E)) ∞ (θ i j) (θ i j).source)
    (θI : ∀ i j,ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,W i)) ∞ (θ i j).symm (θ i j).target)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (lo hi top : I→ℝ)
    (lo₀ : ∀ i,0<lo i) (lohi : ∀ i,lo i<hi i) (hit : ∀ i,hi i<top i) (top1 : ∀ i,top i<1)
    (i₀ : I) (y₀ : Y i₀) :
    let K := c30rTod5SameOriginalCut e c
    ∃ (φ : I→ℝ→ℝ) (p : I→OpenPartialHomeomorph ℝ ℝ) (v : I→ℝ)
      (X : C30RTod5SamePhysicalCutRadius e c φ),
      (∀ i,v i≠0) ∧
      (∀ i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (C.start i)=1 ∧
        (p i).source=Ioi (C.start i) ∧ (∀ x,p i x=φ i x) ∧
        ContDiff ℝ ∞ (p i) ∧ ContDiffOn ℝ ∞ (p i).symm (p i).target) ∧
      (∀ i x,let s : ℝ := if outer i then 1 else -1
        p i x=v i*(Real.exp (s*x)-Real.exp (s*c i))) ∧
    ∃ A : ActualFillingOriginalInteriorAndTerminalCharts (X.radius ∘ (Subtype.val : K→Q)) Q (Σ i,J i) E,
    ∃ R : C30RTod5ActualSameTruncationShellRoster A L I,
      R.label=Sigma.fst ∧ (∀ l,R.side l=Subtype.val ⁻¹' (e l).source) ∧
      (∀ l (q : K),q∈R.side l→X.radius q.val<R.hiOpen l→C.start l<(e l q.val).1) ∧
      (∀ x q,q∈(A.core x).source→q.val∈(extChartAt CutModel x).source ∧
        L (A.core x q)=(extChartAt CutModel x) q.val) ∧
      (∀ x (q : K),0<X.radius q.val→q.val∈(extChartAt CutModel x).source→q∈(A.core x).source) ∧
      (∀ j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) ∧
      (∀ j,(A.terminal j).target=(fun z : Ici (0:ℝ)×E=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart e p θ j).target) ∧
      ∀ j q,q∈(A.terminal j).source→
        ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val := by
  classical
  intro K
  let f (q : Q) := c30rTod5OriginalOrbitCoreChartPacked L q
  have fS (q : Q) : ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ (f q) (f q).source :=
    (c30rTod5_the_literal_original_core_chart_and_its_packed_inverse_are_smooth_on_their_actual_open_domains L q).1
  have fI (q : Q) : ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (f q).symm (f q).target :=
    (c30rTod5_the_literal_original_core_chart_and_its_packed_inverse_are_smooth_on_their_actual_open_domains L q).2
  have packedF(q:Q):ContMDiffOn CutModel 𝓘(ℝ,ℝ×E) ∞ (f q) (f q).source := by
    have z:=fS q
    change ContMDiffOn CutModel ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) ∞ (f q) (f q).source at z
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at z
    exact z
  have packedI(q:Q):ContMDiffOn 𝓘(ℝ,ℝ×E) CutModel ∞ (f q).symm (f q).target := by
    have z:=fI q
    change ContMDiffOn ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) CutModel ∞ (f q).symm (f q).target at z
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at z
    exact z
  have fc (q : Q) : q∈(f q).source :=
    (c30rTod5_the_literal_core_chart_packing_has_its_exact_original_source_and_value L q).2.2
  have θdiff (i : I) (j k : J i) : ContDiffOn ℝ ∞ ((θ i k)∘(θ i j).symm)
      {z|z∈(θ i j).target∧(θ i j).symm z∈(θ i k).source} :=
    contMDiffOn_iff_contDiffOn.mp ((θS i k).comp ((θI i j).mono (fun _ Z=>Z.1)) (fun _ Z=>Z.2))
  have apart : Pairwise (Disjoint on (fun i=>(e i).source)) := by
    intro i j ij
    change Disjoint (e i).source (e j).source
    rw [←rooms i,←rooms j]
    exact C.separate i j ij
  have closed (i : I) : IsClosed {x : Q | x∈(e i).source∧C.start i≤(e i x).1} := by
    have h : {x : Q | x∈(e i).source∧C.start i≤(e i x).1} =
        (C.room i : Set Q)∩(C.depth i) ⁻¹' Ici (C.start i) := by rw [rooms i,depths i]; rfl
    rw [h]
    exact C.closedHigh i (C.start i) le_rfl
  let old : Set Q := (⋃ i,(C.room i : Set Q)∩(C.depth i) ⁻¹' Ioi (C.start i))ᶜ
  have cover (x : Q) : x∈old∨∃ i,x∈(e i).source∧C.start i≤(e i x).1 := by
    by_cases X : x∈old
    · exact Or.inl X
    · have deep : x∈⋃ i,(C.room i : Set Q)∩(C.depth i) ⁻¹' Ioi (C.start i) := by
        by_contra bad
        exact X bad
      obtain ⟨i,xI⟩ := mem_iUnion.mp deep
      have d : C.start i<C.depth i x := xI.2
      exact Or.inr ⟨i,by simpa only [rooms i] using xI.1,by simpa only [depths i] using d.le⟩
  obtain ⟨φ,p,v,X,v0,price,rad,A,R,lab,side,deep,src,read,TS,TT,TR⟩ :=
    c30rTod5_the_same_actual_log_product_roster_keeps_its_exact_signed_shell_and_whole_terminal_angle_domains_with_the_full_gap_inverse_chart
      e a C.start c ab bc target apart closed old C.initialComplement cover outer θ θcov θdiff f fc
      (fun p P=> c30rTod5_the_actual_written_log_products_have_all_their_old_core_and_end_transitions_in_one_native_filling_model
        e θ f p (fun i=>(P i).1.contDiffOn) (fun i=>(P i).2) eS eI θS θI packedF packedI)
      L lo hi top lo₀ lohi hit top1 i₀ y₀
  have ds (x : Q) : (A.core x).source=Subtype.val ⁻¹'
      ((f x).source∩{y:Q|∃ q : K,q.val=y ∧ 0<X.radius q.val}) := by
    rw [src x]
    ext q
    constructor
    · intro h
      exact ⟨h.1,q,rfl,h.2.2⟩
    · rintro ⟨h,y,Y,d⟩
      have same : y=q := Subtype.ext Y
      exact ⟨h,q.property,same ▸ d⟩
  obtain ⟨native,enter⟩ := c30rTod5_the_actual_signed_core_atlas_owns_its_native_chart_entry_exit_and_coordinate_reading
    A L ds read
  exact ⟨φ,p,v,X,v0,price,rad,A,R,lab,side,deep,native,enter,TS,TT,TR⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_clock_book_in_its_own_heterogeneous_angular_models_builds_every_native_signed_cut_and_terminal_room

