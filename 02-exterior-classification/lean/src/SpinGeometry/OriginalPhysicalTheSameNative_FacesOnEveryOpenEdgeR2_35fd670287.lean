import C30RSeatSpin.OriginalPhysicalTheSameAngularCensusKeepsItsActualVerticalCutsAndTheirWholeOriginalNativeAxisRoomsR2
import C30RSeatSpin.OriginalPhysicalAnActualNativeAngularAxisHasExactlyItsTwoDifferentIncidentRegularPhysicalFacesR2
import C30RSeatSpin.OriginalPhysicalEachNativeAngularGraphEdgeIsAttachedAsAWholeOrMissesTheSameActualClosedFaceBoundaryR5

/-! The whole finite angular graph retains a real axis room both on old
arcs and on the same added cuts. In particular all open edges attach to
exactly two whole physical disk boundaries. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem ActualOriginalRegularAngularCensusWithItsCutReads.the_same_line_read_census_gives_one_original_embedded_graph_with_native_axes_at_every_edge
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r)
    (B : ActualOriginalRegularAngularCensusWithItsCutReads (⋃ i : ↥P,(D i.val).actualContour (r i.val))) :
    let S := (⋃i : ↥P,(D i.val).actualContour (r i.val)) ∪ ⋃U∈B.original.original.cuts,closure U
    ∃ G : ActualNativePhysicalAngularSkeletonGraph S,
      ∀ O∈G.edge,∀ x∈O,ActualNativeAngularStraightAxisRoom S x := by
  classical
  let Q := B.original.original
  let I := ↥P
  let C (i : I) := (D i.val).actualContour (r i.val)
  let γ (i : I) := (D i.val).realCircle (r i.val)
  let Contour := ⋃i:I,C i
  let extra := ⋃ W∈Q.cuts,closure W \ W
  have extraF : extra.Finite := by
    apply Q.finiteCuts.biUnion
    intro W hW
    obtain ⟨_,_,_,a,b,ab,e,exactW⟩ := Q.cutPrice W hW
    let B : ActualNativePhysicalAngularGraphEdge W := ⟨a,b,ab,e,exactW⟩
    rw [(B.the_boundary_has_exactly_its_two_distinct_original_endpoints).1]
    exact (Set.finite_singleton _).insert _
  have extraOn : extra⊆Contour := by
    intro z hz
    obtain ⟨W,hw⟩ := mem_iUnion.mp hz
    obtain ⟨hW,hd⟩ := mem_iUnion.mp hw
    exact (Q.cutPrice W hW).2.2.1 hd
  have cc (i : I) : IsClosed (C i) := by
    have lo := (D i.val).inner_pos.trans (H.1 i.val i.property).1
    have hi := (H.1 i.val i.property).2.le
    exact ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact lo.le hi).2.isClosed
  have contourClosed : IsClosed Contour := isClosed_iUnion_of_finite cc
  let Cuts := ⋃W∈Q.cuts,closure W
  have cutsClosed : IsClosed Cuts := Q.finiteCuts.isClosed_biUnion (fun _ _=>isClosed_closure)
  have contacts : Cuts∩Contour⊆extra := by
    rintro z ⟨cut,onOld⟩
    obtain ⟨W,hW⟩ := mem_iUnion.mp cut
    obtain ⟨w,cl⟩ := mem_iUnion.mp hW
    exact mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨w,cl,fun h=>(Q.cutPrice W w).2.1 h onOld⟩⟩
  obtain ⟨G,retained,oldAxis⟩ :=
    every_open_edge_of_the_same_actual_original_contour_graph_has_its_true_signed_axis_before_and_after_adding_the_closed_physical_cuts
      H extra Cuts extraF extraOn cutsClosed contacts
  let L := Σ i : I,↥(G.edge i)
  letI : ∀i : I,Fintype (G.edge i) := fun i=>(G.edgeFinite i).fintype
  let eOpen (p : L) := γ p.1 '' Ioo p.2.val.1 p.2.val.2
  let Old := range eOpen
  let All := Old∪Q.cuts
  have allF : All.Finite := (Set.finite_range eOpen).union Q.finiteCuts
  have oldWhere (O : Set X) (h : O∈Old) : O⊆Contour := by
    obtain ⟨j,rfl⟩ := h
    exact fun z hz=>mem_iUnion.mpr ⟨j.1,G.edge_in_contour j.1 _ j.2.property (image_mono Ioo_subset_Icc_self hz)⟩
  have avoid : ∀O∈All,Disjoint O G.vertex := by
    intro O ho
    rcases ho with m|n
    · obtain ⟨j,rfl⟩ := m
      exact G.edgeInteriorOffVertices j.1 j.2.val j.2.property
    · apply Set.disjoint_left.mpr
      intro z zO zV
      exact (Q.cutPrice O n).2.1 zO (G.vertexInContours zV)
  have dis : All.PairwiseDisjoint id := by
    intro O ho W hw ne
    rcases ho with o|o <;> rcases hw with w|w
    · obtain ⟨⟨i,p⟩,rfl⟩ := o
      obtain ⟨⟨j,q⟩,rfl⟩ := w
      have different : i≠j ∨ p.val≠q.val := by
        by_cases e : i=j
        · subst j
          exact Or.inr (fun eq=>ne (congrArg (eOpen ∘ (fun k : G.edge i=>⟨i,k⟩)) (Subtype.ext eq)))
        · exact Or.inl e
      exact G.distinctEdgeInteriors i j p.val q.val p.property q.property different
    · apply Set.disjoint_left.mpr
      intro z hO hW
      exact (Q.cutPrice W w).2.1 hW (oldWhere O o hO)
    · apply Set.disjoint_left.mpr
      intro z hO hW
      exact (Q.cutPrice O o).2.1 hO (oldWhere W w hW)
    · exact Q.differentCuts o w ne
  have whole : Contour∪(⋃W∈Q.cuts,closure W)=G.vertex∪⋃O∈All,O := by
    ext z
    constructor
    · rintro (old|cuts)
      · rcases G.coversOriginalContours z old with v|⟨i,p,hp,ip⟩
        · exact Or.inl v
        · let j : L := ⟨i,⟨p,hp⟩⟩
          exact Or.inr (mem_iUnion.mpr ⟨eOpen j,mem_iUnion.mpr ⟨Or.inl ⟨j,rfl⟩,ip⟩⟩)
      · obtain ⟨W,hW⟩ := mem_iUnion.mp cuts
        obtain ⟨fee,cl⟩ := mem_iUnion.mp hW
        by_cases m : z∈W
        · exact Or.inr (mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨Or.inr fee,m⟩⟩)
        · exact Or.inl (retained (mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨fee,cl,m⟩⟩))
    · rintro (old|edges)
      · exact Or.inl (G.vertexInContours old)
      · obtain ⟨O,hO⟩ := mem_iUnion.mp edges
        obtain ⟨h,mem⟩ := mem_iUnion.mp hO
        rcases h with old|new
        · exact Or.inl (oldWhere O old mem)
        · exact Or.inr (mem_iUnion.mpr ⟨O,mem_iUnion.mpr ⟨new,subset_closure mem⟩⟩)
  have intervals : ∀ O∈All,∃ A : ActualNativePhysicalAngularGraphEdge O,
      A.start∈G.vertex ∧ A.finish∈G.vertex := by
    intro O ho
    rcases ho with old|fresh
    · obtain ⟨j,rfl⟩ := old
      let p := j.2.val
      let i := j.1
      have ran : 0<r i.val ∧ r i.val≤(D i.val).limit :=
        ⟨(D i.val).inner_pos.trans (H.1 i.val i.property).1,(H.1 i.val i.property).2.le⟩
      have cont : Continuous (γ i) :=
        ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact ran.1.le ran.2).1
      obtain ⟨ab,lv,hv⟩ := G.endpoints i p j.2.property
      obtain ⟨arc,read⟩ := G.arc i p j.2.property
      have cl : closure (eOpen j)=γ i '' Icc p.1 p.2 := by
        apply le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image cont).isClosed)
        rintro _ ⟨t,ht,rfl⟩
        have sub : Ioo p.1 p.2⊆(γ i) ⁻¹' closure (eOpen j) := fun _ hu=>subset_closure ⟨_,hu,rfl⟩
        exact closure_minimal sub (isClosed_closure.preimage cont) ((closure_Ioo ab.ne).symm ▸ ht)
      let e := arc.trans (Homeomorph.setCongr cl.symm)
      have image : (fun t : Icc p.1 p.2=>(e t).val) '' (Subtype.val ⁻¹' Ioo p.1 p.2)=eOpen j := by
        ext z
        constructor
        · rintro ⟨t,ht,e⟩
          exact ⟨t.val,ht,(read t).symm.trans e⟩
        · rintro ⟨t,ht,rfl⟩
          exact ⟨⟨t,Ioo_subset_Icc_self ht⟩,ht,read _⟩
      let B : ActualNativePhysicalAngularGraphEdge (eOpen j) := ⟨p.1,p.2,ab,e,image⟩
      have left : B.start=γ i p.1 := read _
      have right : B.finish=γ i p.2 := read _
      exact ⟨B,left.symm ▸ lv,right.symm ▸ hv⟩
    · obtain ⟨_,_,ends,a,b,ab,e,read⟩ := Q.cutPrice O fresh
      let B : ActualNativePhysicalAngularGraphEdge O := ⟨a,b,ab,e,read⟩
      have left : B.start∈closure O \ O :=
        (B.the_boundary_has_exactly_its_two_distinct_original_endpoints).1.symm ▸ mem_insert _ _
      have right : B.finish∈closure O \ O :=
        (B.the_boundary_has_exactly_its_two_distinct_original_endpoints).1.symm ▸ mem_insert_of_mem _ (mem_singleton _)
      exact ⟨B,retained (mem_iUnion.mpr ⟨O,mem_iUnion.mpr ⟨fresh,left⟩⟩),
        retained (mem_iUnion.mpr ⟨O,mem_iUnion.mpr ⟨fresh,right⟩⟩)⟩
  let F : ActualNativePhysicalAngularSkeletonGraph (Contour∪Cuts) :=
    ⟨G.vertex,G.vertexFinite,All,allF,dis,avoid,whole,intervals⟩
  refine ⟨F,?_⟩
  intro O inF x hx
  change O∈All at inF
  rcases inF with h|h
  · obtain ⟨j,rfl⟩ := h
    exact oldAxis j.1 j.2.val j.2.property x hx
  · exact B.each_actual_added_cut_has_its_same_original_axis_room_everywhere_in_its_open_interior
      contourClosed h hx

theorem ActualOriginalAngularRegularPolygonCensus.each_edge_with_a_native_axis_has_exactly_two_whole_closed_incident_faces
    {C : Set X} (Q : ActualOriginalAngularRegularPolygonCensus C)
    {G : ActualNativePhysicalAngularSkeletonGraph (C∪⋃U∈Q.original.cuts,closure U)}
    (axes : ∀ O∈G.edge,∀ x∈O,ActualNativeAngularStraightAxisRoom (C∪⋃U∈Q.original.cuts,closure U) x)
    {O : Set X} (hO : O∈G.edge) :
    ∃ U V : Set X,U∈Q.original.polygons ∧ V∈Q.original.polygons ∧ U≠V ∧
      ∀ T∈Q.original.polygons,closure O⊆frontier T↔T=U ∨ T=V := by
  obtain ⟨W,_,_⟩ := G.realInterval O hO
  let t : Icc W.left W.right := ⟨(W.left+W.right)/2, by
    constructor <;> linarith [W.width]⟩
  let x := (W.arc t).val
  have ox : x∈O := W.interior_exact ▸ ⟨t,by
    constructor <;> dsimp [t] <;> linarith [W.width],rfl⟩
  obtain ⟨A,xA,z,same⟩ := axes O hO x ox
  obtain ⟨U,V,u,v,diff,reads⟩ :=
    Q.an_actual_straight_axis_room_reads_exactly_two_different_incident_faces_of_the_native_angular_skeleton
      A x xA z same
  refine ⟨U,V,u,v,diff,?_⟩
  intro T good
  constructor
  · exact fun ht=>(reads T good).1 (ht (subset_closure ox))
  · intro sides
    obtain ⟨D⟩ := (Classical.choice (Q.regularCell T good)).the_same_original_cell_has_its_own_round_disk_with_its_exact_physical_frontier
    have hit := (reads T good).2 sides
    exact closure_minimal
      (G.an_edge_touching_the_actual_closed_boundary_with_a_true_injective_arc_at_each_hit_is_wholly_on_that_boundary
        hO (frontier T) isClosed_frontier
        ((Q.original.every_actual_polygon_is_one_full_complement_component_and_its_entire_frontier_lies_on_the_native_graph
          T good).2.le.trans Set.inter_subset_right)
        (fun _ h=>D.each_true_boundary_point_of_that_same_angular_cell_has_its_own_injective_physical_boundary_arc h) ox hit)
      isClosed_frontier

theorem the_true_original_compact_angular_surface_owns_one_polygon_graph_with_actual_axes_and_exactly_two_whole_faces_per_edge
    [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] :
    ∃ (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ),
      ActualOriginalAngularNativeCircleArrangement P D r ∧
      ∃ B : ActualOriginalRegularAngularCensusWithItsCutReads (⋃i:↥P,(D i.val).actualContour (r i.val)),
        let S := (⋃i : ↥P,(D i.val).actualContour (r i.val))∪⋃U∈B.original.original.cuts,closure U
        ∃ G : ActualNativePhysicalAngularSkeletonGraph S,
          (∀ O∈G.edge,∀ x∈O,ActualNativeAngularStraightAxisRoom S x) ∧
          ∀ O∈G.edge,∃ U V : Set X,U∈B.original.original.polygons ∧ V∈B.original.original.polygons ∧ U≠V ∧
            ∀ T∈B.original.original.polygons,closure O⊆frontier T↔T=U ∨ T=V := by
  obtain ⟨P,D,native,h⟩ :=
    the_same_compact_angular_carrier_has_a_finite_cover_kept_by_every_admissible_choice_of_native_disc_radii (X:=X)
  have exactNative (i : X) : (D i).chart=chartAt E (D i).center := by
    rw [(native i).1]
    exact (native i).2
  obtain ⟨r,H⟩ :=
    the_original_finite_native_angular_discs_admit_radii_with_a_finite_transverse_contour_network_and_no_triple_crossing
      D exactNative P
  have keep := h r (fun i hi=>⟨(H.1 i hi).1.le,(H.1 i hi).2.le⟩)
  obtain ⟨B⟩ := the_same_actual_original_angular_regular_census_keeps_the_original_chart_and_vertical_line_of_each_true_cut
    H exactNative keep
  obtain ⟨G,axes⟩ := B.the_same_line_read_census_gives_one_original_embedded_graph_with_native_axes_at_every_edge H
  exact ⟨P,D,r,H,B,G,axes,fun _ ho=>B.original.each_edge_with_a_native_axis_has_exactly_two_whole_closed_incident_faces axes ho⟩

#print axioms ActualOriginalRegularAngularCensusWithItsCutReads.the_same_line_read_census_gives_one_original_embedded_graph_with_native_axes_at_every_edge
#print axioms ActualOriginalAngularRegularPolygonCensus.each_edge_with_a_native_axis_has_exactly_two_whole_closed_incident_faces
#print axioms the_true_original_compact_angular_surface_owns_one_polygon_graph_with_actual_axes_and_exactly_two_whole_faces_per_edge
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
