import TOD6_OTHER_END_ACTUAL_C30R_THE_ONE_SECTION_FROM_THE_ORIGINAL_MARKED_CUT_CARRIES_ALL_COORIENTED_SMOOTH_INTERIOR_GERMS_ITS_OWN_PROPER_PROJECTION_AND_ONE_TRUE_POSITIVE_REMOTE_BRANCH_WITH_ITS_ENTIRE_MIXED_FINITE_EDGE_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_MIXED_FINITE_EDGE_OF_THE_ORIGINAL_DISTINGUISHED_SECTION_HAS_FINITELY_MANY_COMPACT_OPEN_CONNECTED_LABEL_COMPONENTS_WITHOUT_IDENTIFYING_COINCIDENT_PHYSICAL_EVENTS_R3
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_LABEL_ON_THE_WHOLE_FINITE_EDGE_OF_THE_DISTINGUISHED_SECTION_HAS_A_CENTERED_OPEN_ANGULAR_DISK_IN_ITS_ACTUAL_SEPARATED_TOPOLOGY_AND_ITS_OWN_PHYSICAL_INVERSE
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_OPEN_SCREEN_HOMEOMORPHISM_OF_THE_ACTUAL_EDGE_HAS_THE_ORIGINAL_READER_AS_ITS_PARTIAL_COORDINATE_MAP_WITHOUT_CONVERTING_THE_TWO_REAL_ANGLES
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Topology
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
abbrev actualOriginalIntrinsicFiniteLabels (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside) :
    Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :=
  closure (actualS1OriginalInteriorLabels H G)∩{l|l.point∉H.outside}

structure ActualDistinguishedSectionFiniteDisk {H:ClassificationInput (M:=M) (S:=S)}(G:Set H.outside)
    (l:actualOriginalIntrinsicFiniteLabels H G) where
  t:ℝ
  y:SpaceModel
  face:ActualS1NativeTerminalFinitePhysicalFace H l.val.point t y
  side:Set M
  room:ActualS1FiniteHalfRoom l.val.point {u|face.rho u=0} side
  whole:RealFiniteHalfRoomReadsWholeDisk room
  chart:OpenPartialHomeomorph (actualOriginalIntrinsicFiniteLabels H G) LabelPlane
  center:l∈chart.source
  centered:chart l=0
  domain:chart.target=ball 0 room.r
  reads:∀u∈chart.source,chart u=(room.read u.val.point).1
  writes:∀v∈ball (0:LabelPlane) room.r,(chart.symm v).val.point=
    room.write (v,max (room.a v) (room.b v))

theorem ClassificationInput.the_native_separated_finite_labels_of_the_genuine_section_have_their_own_centered_two_disk_with_the_physical_writer_and_reader_in_every_open_label_neighbourhood
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(cl:IsClosed G)(pc:IsPreconnected G)(ne:G.Nonempty)
    (mk:ActualS1CompleteMarkedMixedFiniteEdge H G)(l:actualOriginalIntrinsicFiniteLabels H G)
    (N:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))(No:IsOpen N)(ln:l.val∈N):
    ∃ D:ActualDistinguishedSectionFiniteDisk G l,D.chart.source⊆Subtype.val ⁻¹' N:=by
  classical
  obtain ⟨a,y,A,side,P,O,whole,op,lo,sub,e,base,points,inverse⟩:=
    H.the_whole_real_marked_finite_edge_of_the_same_connected_section_from_the_original_cut_is_locally_an_open_two_disk_in_its_separated_topology_with_its_true_inverse
      G cl pc ne mk l N No ln
  obtain ⟨T,so,targ,center,forward,backward,inv⟩:=
    the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane
      (Homeomorph.refl LabelPlane) (ball (0:LabelPlane) P.r) O isOpen_ball op e ⟨l,lo⟩
  have target:T.target=ball (0:LabelPlane) P.r:=by simpa using targ
  have zero:T l=0:=by
    have h:=forward ⟨0,mem_ball_self P.r_pos⟩
    rw [base] at h
    exact h
  have read(u)(hu:u∈T.source):T u=(P.read u.val.point).1:=by
    let q:O:=⟨u,so ▸ hu⟩
    exact (backward q).trans (inverse q)
  have write(v)(hv:v∈ball (0:LabelPlane) P.r):
      (T.symm v).val.point=P.write (v,max (P.a v) (P.b v)):=by
    let u:ball (0:LabelPlane) P.r:=⟨v,hv⟩
    exact (congrArg (fun q:actualOriginalIntrinsicFiniteLabels H G=>q.val.point) (inv u)).trans (points u)
  exact ⟨⟨a,y,A,side,P,whole,T,center,zero,target,read,write⟩,so.symm ▸ sub⟩

/-- An atlas of the actual compact edge, not of its spacetime image. In
particular it keeps two marked sides even at a common physical event, and
does not impose smoothness on the maximum of the two roots at a corner. -/
theorem ClassificationInput.the_same_R20_section_has_finite_angular_disk_atlas
    (H:ClassificationInput (M:=M) (S:=S))(S₁:OriginalC30RSignedDegreeSection H):
    let E:=actualOriginalIntrinsicFiniteLabels H S₁.sectionSet
    ∃(D:∀x:E,ActualDistinguishedSectionFiniteDisk S₁.sectionSet x)(A:ChartedSpace LabelPlane E)(t:Finset E),
      (∀x:E,A.chartAt x=(D x).chart) ∧
      (∀x:E,∃j∈t,x∈(D j).chart.source) ∧
      (range (fun x:E=>connectedComponent x)).Finite ∧
      (∀x:E,IsClopen (connectedComponent x) ∧ IsCompact (connectedComponent x) ∧ IsConnected (connectedComponent x)):=by
  classical
  let E:=actualOriginalIntrinsicFiniteLabels H S₁.sectionSet
  have hex(x:E):Nonempty (ActualDistinguishedSectionFiniteDisk S₁.sectionSet x):=by
    obtain ⟨D,_⟩:=H.the_native_separated_finite_labels_of_the_genuine_section_have_their_own_centered_two_disk_with_the_physical_writer_and_reader_in_every_open_label_neighbourhood
      S₁.sectionSet S₁.closed S₁.connected S₁.nonempty S₁.mixed x univ isOpen_univ (mem_univ _)
    exact ⟨D⟩
  let D:=fun x:E=>Classical.choice (hex x)
  let A:ChartedSpace LabelPlane E:={
    atlas:=range (fun x:E=>(D x).chart),chartAt:=fun x=>(D x).chart,
    mem_chart_source:=fun x=>(D x).center,chart_mem_atlas:=fun x=>⟨x,rfl⟩}
  let _ :CompactSpace E:=isCompact_iff_compactSpace.mp S₁.mixed.1
  have cover:(univ:Set E)⊆⋃x:E,(D x).chart.source:=fun x _=>mem_iUnion.mpr ⟨x,(D x).center⟩
  obtain ⟨t,sub⟩:=(isCompact_univ:IsCompact (univ:Set E)).elim_finite_subcover
    (fun x:E=>(D x).chart.source) (fun x=>(D x).chart.open_source) cover
  obtain ⟨few,c,_,_⟩:=
    H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space S₁.sectionSet S₁.mixed
  refine ⟨D,A,t,fun _=>rfl,?_,few,fun x=>⟨(c x).1,(c x).2.1,(c x).2.2.1⟩⟩
  intro x
  obtain ⟨j,m⟩:=mem_iUnion.mp (sub (mem_univ x))
  obtain ⟨h,k⟩:=mem_iUnion.mp m
  exact ⟨j,h,k⟩

theorem ClassificationInput.the_one_section_from_the_actual_marked_core_has_one_true_finite_cover_by_physical_angular_disks_on_its_separated_finite_edge_and_only_finitely_many_connected_edge_components
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃S₁:OriginalC30RSignedDegreeSection H,
    let E:=actualOriginalIntrinsicFiniteLabels H S₁.sectionSet
    ∃(D:∀x:E,ActualDistinguishedSectionFiniteDisk S₁.sectionSet x)(A:ChartedSpace LabelPlane E)(t:Finset E),
      (∀x:E,A.chartAt x=(D x).chart) ∧
      (∀x:E,∃j∈t,x∈(D j).chart.source) ∧
      (range (fun x:E=>connectedComponent x)).Finite ∧
      (∀x:E,IsClopen (connectedComponent x) ∧ IsCompact (connectedComponent x) ∧ IsConnected (connectedComponent x)):=by
  classical
  obtain ⟨S₁⟩:=H.the_one_original_raw_marked_section_itself_has_all_the_physical_inputs_to_signed_degree_including_its_true_interior_finite_labels_and_distinguished_remote_sheet core z₀
  refine ⟨S₁,?_⟩
  let E:=actualOriginalIntrinsicFiniteLabels H S₁.sectionSet
  have hex(x:E):Nonempty (ActualDistinguishedSectionFiniteDisk S₁.sectionSet x):=by
    obtain ⟨D,_⟩:=H.the_native_separated_finite_labels_of_the_genuine_section_have_their_own_centered_two_disk_with_the_physical_writer_and_reader_in_every_open_label_neighbourhood
      S₁.sectionSet S₁.closed S₁.connected S₁.nonempty S₁.mixed x univ isOpen_univ (mem_univ _)
    exact ⟨D⟩
  let D:=fun x:E=>Classical.choice (hex x)
  let A:ChartedSpace LabelPlane E:={
    atlas:=range (fun x:E=>(D x).chart),chartAt:=fun x=>(D x).chart,
    mem_chart_source:=fun x=>(D x).center,chart_mem_atlas:=fun x=>⟨x,rfl⟩}
  let _ :CompactSpace E:=isCompact_iff_compactSpace.mp S₁.mixed.1
  have cover:(univ:Set E)⊆⋃x:E,(D x).chart.source:=fun x _=>mem_iUnion.mpr ⟨x,(D x).center⟩
  obtain ⟨t,sub⟩:=(isCompact_univ:IsCompact (univ:Set E)).elim_finite_subcover
    (fun x:E=>(D x).chart.source) (fun x=>(D x).chart.open_source) cover
  obtain ⟨few,c,_,_⟩:=
    H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space S₁.sectionSet S₁.mixed
  refine ⟨D,A,t,fun _=>rfl,?_,few,fun x=>⟨(c x).1,(c x).2.1,(c x).2.2.1⟩⟩
  intro x
  obtain ⟨j,m⟩:=mem_iUnion.mp (sub (mem_univ x))
  obtain ⟨h,k⟩:=mem_iUnion.mp m
  exact ⟨j,h,k⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_one_section_from_the_actual_marked_core_has_one_true_finite_cover_by_physical_angular_disks_on_its_separated_finite_edge_and_only_finitely_many_connected_edge_components
