import C30RSeatSpin.OriginalPhysicalTheWholeOriginalAngularCarrierHasOneCompactSkeletonAndAllItsFiniteGenuinePolygonInteriorsR2
import C30RSeatSpin.OriginalPhysicalTheSameNativeContourGraphRetainsEveryActualAdditionalCutEndpointAsAnOriginalVertex

/-! The compact skeleton is an actual finite embedded graph on exactly
the original angular surface. First retain every new cut endpoint as a
mark of its own old contour; then take the disjoint union of open old
contour edges and the already disjoint real cut edges. Each edge closure
is its actual closed interval, with the specified physical endpoints. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

structure ActualNativePhysicalAngularGraphEdge (O : Set X) where
  left : ℝ
  right : ℝ
  width : left<right
  arc : Icc left right ≃ₜ closure O
  interior_exact : (fun t : Icc left right=>(arc t).val) '' (Subtype.val ⁻¹' Ioo left right)=O

def ActualNativePhysicalAngularGraphEdge.start {O : Set X}
    (B : ActualNativePhysicalAngularGraphEdge O) : X :=
  (B.arc ⟨B.left,le_rfl,B.width.le⟩).val

def ActualNativePhysicalAngularGraphEdge.finish {O : Set X}
    (B : ActualNativePhysicalAngularGraphEdge O) : X :=
  (B.arc ⟨B.right,B.width.le,le_rfl⟩).val

theorem ActualNativePhysicalAngularGraphEdge.the_boundary_has_exactly_its_two_distinct_original_endpoints
    {O : Set X} (B : ActualNativePhysicalAngularGraphEdge O) :
    closure O \ O={B.start,B.finish} ∧ B.start≠B.finish := by
  let l : Icc B.left B.right := ⟨B.left,le_rfl,B.width.le⟩
  let r : Icc B.left B.right := ⟨B.right,B.width.le,le_rfl⟩
  have diff : B.start≠B.finish := by
    intro e
    have q : B.arc l=B.arc r := Subtype.ext e
    exact B.width.ne (congrArg Subtype.val (B.arc.injective q))
  refine ⟨?_,diff⟩
  ext x
  constructor
  · rintro ⟨hc,no⟩
    let q : closure O := ⟨x,hc⟩
    let t := B.arc.symm q
    have reads : (B.arc t).val=x := congrArg Subtype.val (B.arc.apply_symm_apply q)
    by_cases left : t.val=B.left
    · have eq : t=l := Subtype.ext left
      exact Or.inl (reads.symm.trans (congrArg (fun s=>(B.arc s).val) eq))
    by_cases right : t.val=B.right
    · have eq : t=r := Subtype.ext right
      exact Or.inr (reads.symm.trans (congrArg (fun s=>(B.arc s).val) eq))
    exact (no (B.interior_exact ▸
      ⟨t,⟨lt_of_le_of_ne t.property.1 (Ne.symm left),lt_of_le_of_ne t.property.2 right⟩,reads⟩)).elim
  · intro h
    obtain ht|ht : x=B.start ∨ x=B.finish := h
    · subst x
      refine ⟨(B.arc l).property,?_⟩
      intro hm
      have hit : B.start∈(fun t : Icc B.left B.right=>(B.arc t).val) '' (Subtype.val ⁻¹' Ioo B.left B.right) := by
        rwa [B.interior_exact]
      obtain ⟨t,ti,eq⟩ := hit
      have same : t=l := B.arc.injective (Subtype.ext eq)
      have clock : t.val=B.left := congrArg Subtype.val same
      have bad : B.left < t.val := ti.1
      rw [clock] at bad
      exact (lt_irrefl B.left) bad
    · subst x
      refine ⟨(B.arc r).property,?_⟩
      intro hm
      have hit : B.finish∈(fun t : Icc B.left B.right=>(B.arc t).val) '' (Subtype.val ⁻¹' Ioo B.left B.right) := by
        rwa [B.interior_exact]
      obtain ⟨t,ti,eq⟩ := hit
      have same : t=r := B.arc.injective (Subtype.ext eq)
      have clock : t.val=B.right := congrArg Subtype.val same
      have bad : t.val < B.right := ti.2
      rw [clock] at bad
      exact (lt_irrefl B.right) bad

structure ActualNativePhysicalAngularSkeletonGraph (S : Set X) where
  vertex : Set X
  finiteVertex : vertex.Finite
  edge : Set (Set X)
  finiteEdge : edge.Finite
  differentEdges : edge.PairwiseDisjoint id
  verticesOffInteriors : ∀ O∈edge,Disjoint O vertex
  skeleton_exact : S=vertex∪⋃O∈edge,O
  realInterval : ∀O∈edge,∃ B : ActualNativePhysicalAngularGraphEdge O,
    B.start∈vertex ∧ B.finish∈vertex

theorem ActualOriginalAngularPolygonAndEdgeCensus.the_same_actual_skeleton_is_one_finite_original_graph_with_closed_interval_edges
    [T2Space X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r)
    (Q : ActualOriginalAngularPolygonAndEdgeCensus (⋃ i : ↥P,(D i.val).actualContour (r i.val))) :
    Nonempty (ActualNativePhysicalAngularSkeletonGraph
      ((⋃i : ↥P,(D i.val).actualContour (r i.val))∪⋃W∈Q.cuts,closure W)) := by
  classical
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
  obtain ⟨G,retained⟩ :=
    the_same_finite_original_contour_network_retains_every_additional_actual_cut_endpoint_as_a_vertex H extra extraF extraOn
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
  refine ⟨⟨G.vertex,G.vertexFinite,All,allF,dis,avoid,whole,?_⟩⟩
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

theorem the_actual_compact_smooth_angle_surface_has_its_own_finite_embedded_angular_skeleton_and_polygon_faces
    [T2Space X] [CompactSpace X] [ChartedSpace OriginalNativeAnglePlane X]
    [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X] :
    ∃ (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ),
      ActualOriginalAngularNativeCircleArrangement P D r ∧
      ∃ Q : ActualOriginalAngularPolygonAndEdgeCensus (⋃i:↥P,(D i.val).actualContour (r i.val)),
        Nonempty (ActualNativePhysicalAngularSkeletonGraph
          ((⋃i:↥P,(D i.val).actualContour (r i.val))∪⋃O∈Q.cuts,closure O)) := by
  obtain ⟨P,D,native,h⟩ :=
    the_same_compact_angular_carrier_has_a_finite_cover_kept_by_every_admissible_choice_of_native_disc_radii (X:=X)
  have native' (i : X) : (D i).chart=chartAt OriginalNativeAnglePlane (D i).center := by
    rw [(native i).1]
    exact (native i).2
  obtain ⟨r,H⟩ := the_original_finite_native_angular_discs_admit_radii_with_a_finite_transverse_contour_network_and_no_triple_crossing
    D native' P
  have keep := h r (fun i hi=>⟨(H.1 i hi).1.le,(H.1 i hi).2.le⟩)
  obtain ⟨Q⟩ := the_same_actual_original_angular_carrier_is_covered_by_its_finite_true_polygon_interiors_and_cut_edges
    H native' keep
  exact ⟨P,D,r,H,Q,Q.the_same_actual_skeleton_is_one_finite_original_graph_with_closed_interval_edges H⟩

#print axioms ActualNativePhysicalAngularGraphEdge.the_boundary_has_exactly_its_two_distinct_original_endpoints
#print axioms ActualOriginalAngularPolygonAndEdgeCensus.the_same_actual_skeleton_is_one_finite_original_graph_with_closed_interval_edges
#print axioms the_actual_compact_smooth_angle_surface_has_its_own_finite_embedded_angular_skeleton_and_polygon_faces
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

