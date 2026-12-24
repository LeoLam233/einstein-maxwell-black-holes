import C30RSeatSpin.OriginalPhysicalTheBareMatchedExteriorRetainsTheLiteralRawMaterialCollarsInsideItsOwnNormalizedClockBook
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedCutoffCollarAndItsOldSphericalMaterialWriterHaveExactlyTheSameTrueEndFilterR2
import C30RSeatSpin.OriginalPhysicalEveryTrueAngularComponentOfTheSameBareR20CountedEndRosterIsItsOwnTopologicalTwoSphere
import C30RSeatSpin.OriginalPhysicalEveryTrueAngularComponentOfTheSameBareR20CountedEndRosterIsActuallySimplyConnectedR2

/-! The compact pair used by the mass and Spin arguments is on the
same quotient and the same normalized global clock. Its mod-two
homology identifies the angular carriers of that very roster.
It is not necessary to choose a second degree section to obtain
the physical old cutoff and unnormalized material sphere. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology CategoryTheory Limits Tod4 C30RSeatEnds
open RestHarmonic Recovery SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 13000000

universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem the_same_matched_normalized_clock_book_without_another_degree_section_pays_the_relative_second_homology_and_the_actual_angle_spheres_and_simple_connectedness
    {H : ClassificationInput (M:=M) (S:=S)} (R : OriginalC30RSignedDegreeSection H)
    (C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet)))
    (outer : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (inner : ∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥i.val))
    (lo : ℝ) (low : edgeComponents R.sectionSet→ℝ)
    (ot : outer.target=Ioi lo×ˢ(univ:Set ActualEndUnitSphere))
    (it : ∀i,(inner i).target=Ioi (low i)×ˢ(univ:Set ↥i.val))
    (os : (C.room none : Set (OrbitSpace H.flow H.outside))=outer.source)
    (od : C.depth none=(fun q=>(outer q).1))
    (ins : ∀i,(C.room (some i):Set (OrbitSpace H.flow H.outside))=(inner i).source ∧
      C.depth (some i)=(fun q=>(inner i q).1)) :
    let Q:=OrbitSpace H.flow H.outside
    let I:=edgeComponents R.sectionSet
    let Y (i:I):=↥i.val
    ∃ (F : ∀j:Option I,ActualTopologicalProductCollar Q (actualCountedNativeAngles Y j))
      (b : Option I→ℝ) (J : Finset (Option I)),
      (∀j,j∈J) ∧ (∀j,C.start j<b j) ∧
      originalDistinctAngularEndCut F b J=(⋃j,(C.above j (b j):Set Q))ᶜ ∧
      ActualCountedFiniteCutHomology F b J ∧
      ActualR20NativeEndAngularTopologicalSphere R ∧
      ∀i:I,SimplyConnectedSpace ↥i.val := by
  classical
  intro Q I Y
  letI : Finite I :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).1.to_subtype
  let W := actualCountedNativeAngles Y
  let L : (ℝ×ActualEndUnitSphere)≃ₜ(ℝ×W none) :=
    (Homeomorph.refl ℝ).prodCongr Homeomorph.ulift.symm
  let o := outer.trans L.toOpenPartialHomeomorph
  have os' : o.source=outer.source := by
    ext q
    change (q∈outer.source ∧ L (outer q)∈(univ:Set (ℝ×W none))) ↔ _
    simp
  have ot' : o.target=Ioi lo×ˢ(univ:Set (W none)) := by
    ext x
    change (x∈(univ:Set (ℝ×W none)) ∧ L.symm x∈outer.target) ↔ _
    rw [ot]
    simp only [mem_univ,true_and,mem_prod,and_true]
    rfl
  have oD (q:Q) : (o q).1=(outer q).1 := rfl
  let E : ∀j:Option I,OpenPartialHomeomorph Q (ℝ×W j)
    | none=>o
    | some i=>inner i
  let a : Option I→ℝ | none=>lo | some i=>low i
  let d (j:Option I) := max (a j) (C.start j)
  let b (j:Option I) := d j+1
  have td (j:Option I) : C.start j≤d j := le_max_right _ _
  have db (j:Option I) : d j<b j := lt_add_one _
  have ts (j:Option I) : C.start j<b j := (td j).trans_lt (db j)
  have tar (j:Option I) : (E j).target=Ioi (a j)×ˢ(univ:Set (W j)) := by
    cases j with
    | none => exact ot'
    | some i => exact it i
  have source (j:Option I) : (E j).source=(C.room j:Set Q) := by
    cases j with
    | none => exact os'.trans os.symm
    | some i => exact (ins i).1.symm
  have read (j:Option I) : (fun q=>(E j q).1)=C.depth j := by
    cases j with
    | none => exact (funext oD).trans od.symm
    | some i => exact (ins i).2.symm
  have closed (j:Option I) (r:ℝ) (hr:d j<r) : IsClosed {q|q∈(E j).source ∧ r≤(E j q).1} := by
    have k := C.closedHigh j r ((td j).trans hr.le)
    rw [←source j,←read j] at k
    exact k
  have separate : Pairwise (fun i j=>Disjoint (E i).source (E j).source) := by
    intro i j ne
    rw [source i,source j]
    exact C.separate i j ne
  have tails (j:Option I) :
      originalNativeLogStrictDepth (E j) (b j)=(C.above j (b j):Set Q) := by
    ext q
    change (q∈(E j).source ∧ b j<(E j q).1) ↔ q∈(C.room j:Set Q) ∧ b j<C.depth j q
    rw [source j,congrFun (read j) q]
  have cc : IsCompact (⋃j,(C.above j (b j):Set Q))ᶜ :=
    c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C b (fun j=>(ts j).le)
  have ct : IsCompact (⋃j,originalNativeLogStrictDepth (E j) (b j))ᶜ := by
    simp only [tails]
    exact cc
  let ad (j:Option I) : a j≤d j := le_max_left _ _
  obtain ⟨J,all,cut,rel,fill,rep⟩ :=
    the_same_original_finite_log_collar_family_already_pays_its_actual_cut_pair_and_all_its_unreplaced_angular_cycles
      H E a d b tar ad db closed separate ct
  let F (j:Option I) : ActualTopologicalProductCollar Q (W j) :=
    originalPhysicalLogCollarOfNativeChart (E j) (tar j) (ad j) (closed j)
  have eq : originalDistinctAngularEndCut F b J=(⋃j,(C.above j (b j):Set Q))ᶜ := by
    simpa only [tails] using cut
  have fi (i : I) (x : Y i) (z : NativeChain (Y i) 1) (hz : nativeDel1 (Y i) z=0) :
      ∃v : NativeChain (Y i) 2,nativeDel2 (Y i) v=z := fill (some i) x z hz
  exact ⟨F,b,J,all,ts,eq,⟨eq.symm ▸ cc,rel,fi,rep⟩,
    each_actual_original_R20_angle_is_its_own_topological_sphere_from_its_own_smooth_atlas_and_original_mod_two_fillings R fi,
    each_actual_original_R20_angle_is_simply_connected_from_its_own_smooth_atlas_and_original_mod_two_fillings R fi⟩

structure ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock
    {H : ClassificationInput (M:=M) (S:=S)} (R : OriginalC30RSignedDegreeSection H)
    (i : edgeComponents R.sectionSet) (D : PhysicalReferenceForOneOriginalMark R i)
    (C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet)))
    (A : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) where
  P : RestMassActualEscapingCollar A
  floor : ℝ
  room : P.U=(C.above (some i) floor:Set (OrbitSpace H.flow H.outside))
  depth : P.σ=C.depth (some i)
  base : P.base=floor+2
  deep : ∀d:ℝ,∃q∈P.U,d≤P.σ q
  I : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere)
  angle : ActualEndUnitSphere≃ₜ↥i.val
  lo : ℝ
  start : ℝ
  late : lo<start
  target : I.target=Ioi lo×ˢ(univ:Set ActualEndUnitSphere)
  same : I.source⊆P.U
  closed : IsClosed {q|q∈I.source ∧ start≤(I q).1}
  material : ∀s>lo,∀y:ActualEndUnitSphere,∃r:↥(Ioo (0:ℝ) D.a),
    r.val=Real.exp (-s) ∧ I.symm (s,y)=D.b (r,angle y)
  cofinal : ∀d:ℝ,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,
    q∈I.source ∧ max start d≤(I q).1

theorem every_actual_mark_of_one_fixed_original_matched_roster_pays_its_old_native_cutoff_and_literal_material_spherical_chart_from_its_own_normalized_smooth_clock_and_compact_core
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    (adm : RestActualOriginalPhysicalEndReceipt H τ) (R : OriginalC30RSignedDegreeSection H)
    (D : ∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (C₀ C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet)))
    (outer : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (W : ∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C₀ (some i))
    (e : ∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥i.val))
    (lo : ℝ) (raw : edgeComponents R.sectionSet→ℝ)
    (ot : outer.target=Ioi lo×ˢ(univ:Set ActualEndUnitSphere))
    (os : (C.room none:Set (OrbitSpace H.flow H.outside))=outer.source)
    (od : C.depth none=(fun q=>(outer q).1))
    (norm : ∀i,(C.room (some i):Set (OrbitSpace H.flow H.outside))=(W i).chart.source ∧
      C.depth (some i)=(fun q=>((W i).chart q).1))
    (orig : ∀i,(C₀.room (some i):Set (OrbitSpace H.flow H.outside))=(e i).source ∧
      C₀.depth (some i)=(fun q=>(e i q).1) ∧ (e i).target=Ioi (raw i)×ˢ(univ:Set ↥i.val) ∧
      ∀s>raw i,∀y:↥i.val,∃r:↥(Ioo (0:ℝ) (D i).a),
        r.val=Real.exp (-s) ∧ (e i).symm (s,y)=(D i).b (r,y))
    (A : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ∀i:edgeComponents R.sectionSet,Nonempty (ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C A) := by
  classical
  let Q := OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro ai i
  obtain ⟨_,_,_,_,_,_,_,spheres,_⟩ :=
    the_same_matched_normalized_clock_book_without_another_degree_section_pays_the_relative_second_homology_and_the_actual_angle_spheres_and_simple_connectedness
      R C outer (fun j=>(W j).chart) lo (fun j=>(W j).low) ot (fun j=>(W j).target) os od norm
  obtain ⟨sphere⟩ := spheres i
  obtain ⟨x,xr⟩ := i.property
  have g := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
  letI : CompactSpace ↥i.val := isCompact_iff_compactSpace.mp (xr ▸ g.2.1)
  letI : ConnectedSpace ↥i.val := isConnected_iff_connectedSpace.mp (xr ▸ isConnected_connectedComponent)
  letI : Finite (edgeComponents R.sectionSet) :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
  let w := W i
  letI : ChartedSpace (ℝ×ℝ) ↥i.val := w.charted
  have s : ContMDiffOn CutModel RModel ∞ (fun q=>(w.chart q).1) w.chart.source :=
    contMDiff_fst.comp_contMDiffOn w.smooth.1
  obtain ⟨ro,rd,rt,physical⟩ := orig i
  have inside : w.chart.source⊆(e i).source := ro ▸ w.source
  obtain ⟨P,a,I,l,start,src,dep,base,deep,rl,ls,target,_,same,inv,closed,cofinal⟩ :=
    the_same_normalized_smooth_cutoff_depth_and_the_original_material_sphere_read_exactly_one_counted_end_without_identifying_their_radius_functions
      A ai C₀ (some i) (e i) w.chart (raw i) w.low w.cut rt w.target w.deep ro rd inside w.closed w.cofinal s sphere
  have psrc : P.U=(C.above (some i) (w.cut+1):Set Q) := by
    rw [src]
    change {q|q∈w.chart.source ∧ w.cut+1<(w.chart q).1} =
      {q|q∈(C.room (some i):Set Q) ∧ w.cut+1<C.depth (some i) q}
    rw [(norm i).1,(norm i).2]
  have pdep : P.σ=C.depth (some i) := (funext dep).trans (norm i).2.symm
  refine ⟨⟨P,w.cut+1,psrc,pdep,base,deep,I,a,l,start,ls,target,same,closed,?_,cofinal⟩⟩
  intro s hs y
  obtain ⟨r,rad,point⟩ := physical s (rl.trans hs) (a y)
  exact ⟨r,rad,(inv s y).trans point⟩

#print axioms the_same_matched_normalized_clock_book_without_another_degree_section_pays_the_relative_second_homology_and_the_actual_angle_spheres_and_simple_connectedness
#print axioms every_actual_mark_of_one_fixed_original_matched_roster_pays_its_old_native_cutoff_and_literal_material_spherical_chart_from_its_own_normalized_smooth_clock_and_compact_core
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
