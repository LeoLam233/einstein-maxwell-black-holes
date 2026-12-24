import C30RSeatSpin.OriginalPhysicalTheExactEndClockAndGaussSpinRetainTheSameOriginalSectionReadersAndEveryPhysicalConstitutiveRow

/-! On the actual bare unit-clock solver book, the selected inner packets
belong to the initial ADM receipt while the solved physical section and
all its Gauss rows belong to its single matched stationary product. The
physical angular/readout data require only the exact same chart and
depth on the same mark. No equality of the two ADM receipts, zero
sections, or artificial cutoff parameters is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinClifford PairedGeometry RestHarmonic C30RSeatEnds
open SpinEnd EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
local notation "ProdAngle" => ModelWithCorners.prod (𝓘(ℝ,ℝ)) Jℝ

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => (OrbitSpace H.flow H.outside)

theorem the_fixed_actual_material_clock_packets_and_the_same_solved_clock_keep_the_original_Gauss_Spin_and_all_four_real_rows_without_equating_distinct_ADM_records
    (adm clockAdm : RestActualOriginalPhysicalEndReceipt H τ) (R : OriginalC30RSignedDegreeSection H)
    (old book : ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (packet : ∀i : edgeComponents R.sectionSet,
      C30RTod5OneActualNormalizedInnerRimClock clockAdm (Y:=↥i.val) old (some i))
    (registered : ∀i : edgeComponents R.sectionSet,
      (book.room (some i):Set Q)=(packet i).chart.source ∧
      book.depth (some i)=fun q=>((packet i).chart q).1)
    (outer : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)) (a₀ : ℝ)
    (outerTarget : outer.target=Ioi a₀ ×ˢ (univ : Set ActualEndUnitSphere))
    (outerRoom : (book.room none : Set Q)=outer.source)
    (outerDepth : book.depth none=fun q=>(outer q).1)
    (A : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo A)
    {t Rₕ : Q→ℝ} {electric magnetic : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t Rₕ electric magnetic) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (σ : Q→H.actualOutsideOpen) (θ : ℝ) (K₀ : Q→M3)
    (registeredPhysical : ∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H adm σ A θ q
      (G.S q) (K₀ q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (hand : ∀p,o.sign p (A.chart p p)=G.sigma p)
    (ADMpoint : Q) (R₀ : ℝ) (R₀p : 0≤R₀)
    (round : (A.chart ADMpoint).target={z : SpaceModel | R₀<‖z‖})
    (af : outer.source⊆(A.chart ADMpoint).source)
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ v w,A.metric p z v w=A.metric p z w v)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    letI : Nonempty Q := ⟨ADMpoint⟩
    letI : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
    (∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ∃ (B : ActualSpatialMetricAtlas Q) (o' : RestActualSpatialClosedOrientedTwo B)
      (electric' magnetic' : RestActualSpatialDivergenceField B)
      (G' : ActualUnreflectedPhysicalPairedGeometry t Rₕ electric' magnetic') (G₁' : ActualHorizontalPairedFirstGeometry G')
      (F : ActualC30RMarkedSpinLift B),
      B.chart ADMpoint=A.chart ADMpoint ∧ B.volume=A.volume ∧ B.metric=A.metric ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p) (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
      (∀p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) ∧
      (∀p,SimplyConnectedSpace (B.chart p).source) ∧
      (∀p z,z∈(B.chart p).target→F.coframe p z=actualPhysicalOrientedSpinCoframe (G'.sigma p) (B.metric p z)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame F (B.chart ADMpoint)) ∧
      o'.sign=o.sign ∧ o'.form=o.form ∧
      G'.S=G.S ∧ G'.sigma=G.sigma ∧ G'.fE=G.fE ∧ G'.X=G.X ∧ G'.db=G.db ∧ G'.b=G.b ∧ G₁'.K=G₁.K ∧
      electric'.vector=electric.vector ∧ magnetic'.vector=magnetic.vector ∧
      electric'.divergence=electric.divergence ∧ magnetic'.divergence=magnetic.divergence ∧
      (∀p,(B.chart p : Q→SpaceModel)=(A.chart p : Q→SpaceModel) ∧
        ((B.chart p).symm : SpaceModel→Q)=((A.chart p).symm : SpaceModel→Q)) ∧
      ∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H adm σ B θ q
        (G'.S q) (K₀ q) (G'.fE q) (G'.X q) (G'.db q) (G'.b q) := by
  classical
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  intro fw bw
  let I := edgeComponents R.sectionSet
  let Y (i : I) := ↥i.val
  let W := actualCountedNativeAngles Y
  letI : T2Space Q := H.actualOutsideOrbitT2
  letI : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  letI : SimplyConnectedSpace Q :=
    the_bare_original_smooth_stationary_quotient_retracts_from_its_own_simply_connected_Doc_before_either_maximal_section H
  letI : Nonempty Q := ⟨ADMpoint⟩
  letI : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  letI : Finite I :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).1.to_subtype
  have lc (i : I) : IsCompact i.val := by
    obtain ⟨x,hx⟩ := i.property
    have form : connectedComponent x=i.val := hx
    have geom := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 x
    exact form ▸ geom.2.1
  have point (i : I) : Nonempty (Y i) := by
    obtain ⟨x,hx⟩ := i.property
    have f : connectedComponent x=i.val := hx
    exact ⟨⟨x,f ▸ mem_connectedComponent⟩⟩
  letI : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
  letI : T2Space (edgeOf R.sectionSet) := inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI (i : I) : T2Space (Y i) := inferInstanceAs (T2Space ↥i.val)
  letI (i : I) : CompactSpace (Y i) := isCompact_iff_compactSpace.mp (lc i)
  let lift : (ℝ×ActualEndUnitSphere)≃ₜ(ℝ×W none) :=
    (Homeomorph.refl ℝ).prodCongr Homeomorph.ulift.symm
  let L := outer.trans lift.toOpenPartialHomeomorph
  have LS : L.source=outer.source := by
    ext q
    change q∈outer.source ∧ lift (outer q)∈(univ : Set (ℝ×W none)) ↔ q∈outer.source
    simp
  have LT : L.target=Ioi a₀ ×ˢ (univ : Set (W none)) := by
    ext x
    change x∈(univ : Set (ℝ×W none)) ∧ lift.symm x∈outer.target ↔
      x∈Ioi a₀ ×ˢ (univ : Set (W none))
    rw [outerTarget]
    simp only [mem_univ,true_and,mem_prod,and_true]
    rfl
  let E : ∀i:Option I,OpenPartialHomeomorph Q (ℝ×W i)
    | none=>L
    | some i=>(packet i).chart
  let a (j : Option I) := j.elim a₀ (fun i=>(packet i).low)
  let d (j : Option I) := max (book.start j) (a j)
  let b (j : Option I) := d j+1
  have et (j : Option I) : (E j).target=Ioi (a j) ×ˢ (univ : Set (W j)) := by
    cases j with
    | none=>exact LT
    | some i=>exact (packet i).target
  have er (j : Option I) : (book.room j : Set Q)=(E j).source := by
    cases j with
    | none=>exact outerRoom.trans LS.symm
    | some i=>exact (registered i).1
  have ed (j : Option I) : book.depth j=fun q=>(E j q).1 := by
    cases j with
    | none=>exact outerDepth
    | some i=>exact (registered i).2
  have dlate (j : Option I) : book.start j≤d j := le_max_left _ _
  have ad (j : Option I) : a j≤d j := le_max_right _ _
  have db (j : Option I) : d j<b j := lt_add_one _
  have closed (j : Option I) (s : ℝ) (hs : d j<s) :
      IsClosed {q : Q | q∈(E j).source ∧ s≤(E j q).1} := by
    have h := book.closedHigh j s ((dlate j).trans hs.le)
    rw [er j,ed j] at h
    exact h
  have sep : Pairwise (fun i j=>Disjoint (E i).source (E j).source) := by
    intro i j ne
    simpa only [←er i,←er j] using book.separate i j ne
  have exactF (i : Option I) : originalNativeLogStrictDepth (E i) (b i)=(book.above i (b i):Set Q) := by
    ext q
    change (q∈(E i).source ∧ b i<(E i q).1) ↔ q∈(book.room i : Set Q) ∧ b i<book.depth i q
    rw [er i,ed i]
  have cmp : IsCompact (⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ := by
    simpa only [exactF] using c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth
      book b (fun i=>(dlate i).trans (db i).le)
  obtain ⟨J,all,cut,rel,angular,erep⟩ :=
    the_same_original_finite_log_collar_family_already_pays_its_actual_cut_pair_and_all_its_unreplaced_angular_cycles
      H E a d b et ad db closed sep cmp
  have sph := each_actual_original_R20_angle_is_its_own_topological_sphere_from_its_own_smooth_atlas_and_original_mod_two_fillings
    R (fun i p=>angular (some i) p)
  have isc := each_actual_original_R20_angle_is_simply_connected_from_its_own_smooth_atlas_and_original_mod_two_fillings
    R (fun i p=>angular (some i) p)
  let index : {j : Option I // j≠none}→I
    | ⟨none,hn⟩=>False.elim (hn rfl)
    | ⟨some i,_⟩=>i
  let Z (j : {j : Option I // j≠none}) := Y (index j)
  letI (i : {j : Option I // j≠none}) : TopologicalSpace (Z i) := inferInstanceAs (TopologicalSpace (Y (index i)))
  letI (i : {j : Option I // j≠none}) : T2Space (Z i) := inferInstanceAs (T2Space (Y (index i)))
  letI (i : {j : Option I // j≠none}) : CompactSpace (Z i) := inferInstanceAs (CompactSpace (Y (index i)))
  letI (i : {j : Option I // j≠none}) : ChartedSpace Ang (Z i) := (packet (index i)).charted
  letI (i : {j : Option I // j≠none}) : IsManifold Jℝ ∞ (Z i) := (packet (index i)).manifold
  let F (i : {j : Option I // j≠none}) : OpenPartialHomeomorph Q (ℝ×Z i) := (packet (index i)).chart
  let r (i : {j : Option I // j≠none}) := b (some (index i))
  have inside (i : {j : Option I // j≠none}) (z : Z i) : (r i,z)∈(F i).target := by
    change (r i,z)∈(packet (index i)).chart.target
    rw [(packet (index i)).target]
    exact ⟨(ad (some (index i))).trans_lt (db _),mem_univ _⟩
  have ew (i : {j : Option I // j≠none}) :
      ContMDiffOn CutModel ProdAngle ∞ (F i) (F i).source := (packet (index i)).smooth.1
  have ei (i : {j : Option I // j≠none}) :
      ContMDiffOn ProdAngle CutModel ∞ (F i).symm (F i).target := (packet (index i)).smooth.2
  have same : ∀i : {j : Option I // j≠none},range (fun y : W i.val=>(E i.val).symm (b i.val,y))=
      range (fun z : Z i=>(F i).symm (r i,z)) := by
    rintro ⟨(_|i),h⟩
    · exact (h rfl).elim
    · rfl
  have wc : ∀i : {j : Option I // j≠none},CompactSpace (W i.val) := by
    rintro ⟨(_|i),h⟩
    · exact (h rfl).elim
    · exact inferInstanceAs (CompactSpace (Y i))
  have ws : ∀i : {j : Option I // j≠none},SimplyConnectedSpace (W i.val) := by
    rintro ⟨(_|i),h⟩
    · exact (h rfl).elim
    · exact isc i
  have sphere : ∀i : {j : Option I // j≠none},W i.val≃ₜactualTopologicalAngularStandardSphere := by
    rintro ⟨(_|i),h⟩
    · exact (h rfl).elim
    · exact Classical.choice (sph i)
  have origin : ∀i : {j : Option I // j≠none},W i.val := by
    rintro ⟨(_|i),h⟩
    · exact (h rfl).elim
    · exact Classical.choice (point i)
  obtain ⟨B,o',electric',magnetic',G',G₁',W',admEq,vol,met,sf,si,tr,sc,coframe,frame,os,of,
    slots,sg,ef,shift,db',sb,KH,ee,ez,de,dz,rr⟩ :=
    the_same_measured_gauss_book_and_finite_material_levels_make_the_original_marked_spin_and_retain_every_original_written_coordinate
      A o G G₁ hand fw bw E a d b et ad db closed sep cmp none ADMpoint R₀ R₀p round
      (fun q h=>af (LS ▸ h)) wc ws sphere origin Z F r inside ew ei same unit sym pos diff
  refine ⟨B,o',electric',magnetic',G',G₁',W',admEq,vol,met,sf,si,tr,sc,coframe,frame,os,of,
    slots,sg,ef,shift,db',sb,KH,ee,ez,de,dz,rr,?_⟩
  intro q
  rw [slots,ef,shift,db',sb]
  exact (the_same_written_chart_restrictions_preserve_the_original_affine_spacetime_room_and_all_registered_physical_rows
    adm σ A B met (fun p=>(rr p).1) (fun p=>(rr p).2) θ q
    (G.S q) (K₀ q) (G.fE q) (G.X q) (G.db q) (G.b q)).mpr (registeredPhysical q)

#print axioms the_fixed_actual_material_clock_packets_and_the_same_solved_clock_keep_the_original_Gauss_Spin_and_all_four_real_rows_without_equating_distinct_ADM_records
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
