import C30RSeatSpin.OriginalPhysicalTheActualCompactAngularSurfaceHasItsOwnFiniteEmbeddedSkeletonWithExactPolygonComplementR3
import Mathlib.Topology.Order.IntermediateValue
import C30RSeatSpin.OriginalPhysicalEachActualAngularFaceHasItsOwnRoundDiskAndTrueLocalBoundaryArcR2

/-! An embedded circle in the genuine finite angular graph cannot leave
an edge at an interior point. Its own injective arc through that point is
a strictly monotone arc in the edge coordinate and traverses an open
part of that same edge. Hence edge incidence is both open and closed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem ActualNativePhysicalAngularSkeletonGraph.each_open_edge_is_intrinsically_open_in_the_same_native_skeleton
    {S : Set X} (G : ActualNativePhysicalAngularSkeletonGraph S) {O : Set X} (own : O∈G.edge) :
    ∃ A : Set X,IsOpen A ∧ S∩A=O := by
  let other := G.edge \ {O}
  have otherF : other.Finite := G.finiteEdge.subset sdiff_subset
  let Bad := G.vertex∪⋃ W∈other,closure W
  have bc : IsClosed Bad := G.finiteVertex.isClosed.union
    (otherF.isClosed_biUnion (fun _ _=>isClosed_closure))
  refine ⟨Badᶜ,bc.isOpen_compl,?_⟩
  ext x
  constructor
  · rintro ⟨sx,n⟩
    rw [G.skeleton_exact] at sx
    rcases sx with v|edge
    · exact (n (Or.inl v)).elim
    · obtain ⟨W,e⟩ := mem_iUnion.mp edge
      obtain ⟨we,xw⟩ := mem_iUnion.mp e
      by_cases eq : W=O
      · exact eq ▸ xw
      · exact (n (Or.inr (mem_iUnion.mpr ⟨W,mem_iUnion.mpr
          ⟨⟨we,fun whom=>eq (mem_singleton_iff.mp whom)⟩,subset_closure xw⟩⟩))).elim
  · intro xo
    refine ⟨G.skeleton_exact.symm ▸ Or.inr (mem_iUnion.mpr ⟨O,mem_iUnion.mpr ⟨own,xo⟩⟩),?_⟩
    intro bx
    rcases bx with v|edge
    · exact Set.disjoint_left.mp (G.verticesOffInteriors O own) xo v
    · obtain ⟨W,e⟩ := mem_iUnion.mp edge
      obtain ⟨we,xw⟩ := mem_iUnion.mp e
      by_cases wi : x∈W
      · have ne : O≠W := fun eq=>we.2 (eq ▸ mem_singleton O)
        exact Set.disjoint_left.mp (G.differentEdges own we.1 ne) xo wi
      · obtain ⟨B,bl,br⟩ := G.realInterval W we.1
        have atEnd : x∈({B.start,B.finish} : Set X) := by
          rw [←(B.the_boundary_has_exactly_its_two_distinct_original_endpoints).1]
          exact ⟨xw,wi⟩
        have vv : x∈G.vertex := by
          have hit : x=B.start ∨ x=B.finish := atEnd
          exact hit.elim (fun ex=>ex.symm ▸ bl) (fun ex=>ex.symm ▸ br)
        exact Set.disjoint_left.mp (G.verticesOffInteriors O own) xo vv

private theorem one_continuous_real_arc_injective_on_the_true_closed_interval_covers_a_neighbourhood_of_its_middle
    (d : ℝ) (dp : 0<d) (u : ℝ→ℝ) (uc : ContinuousOn u (Icc (-d) d))
    (ui : InjOn u (Icc (-d) d)) :
    ∃ A : Set ℝ,IsOpen A ∧ u 0∈A ∧ A⊆u '' Icc (-d) d := by
  have lr : -d≤d := by linarith
  have mid : (0:ℝ)∈Icc (-d) d := ⟨by linarith,dp.le⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' lr uc ui with inc|dec
  · refine ⟨Ioo (u (-d)) (u d),isOpen_Ioo,?_ ,?_⟩
    · exact ⟨inc (left_mem_Icc.mpr lr) mid (neg_lt_zero.mpr dp),
        inc mid (right_mem_Icc.mpr lr) dp⟩
    · exact Ioo_subset_Icc_self.trans (intermediate_value_Icc lr uc)
  · refine ⟨Ioo (u d) (u (-d)),isOpen_Ioo,?_ ,?_⟩
    · exact ⟨dec mid (right_mem_Icc.mpr lr) dp,dec (left_mem_Icc.mpr lr) mid (neg_lt_zero.mpr dp)⟩
    · exact Ioo_subset_Icc_self.trans (intermediate_value_Icc' lr uc)

theorem ActualNativePhysicalAngularSkeletonGraph.an_edge_touching_the_actual_closed_boundary_with_a_true_injective_arc_at_each_hit_is_wholly_on_that_boundary
    {S : Set X} (G : ActualNativePhysicalAngularSkeletonGraph S) {O : Set X} (own : O∈G.edge)
    (K : Set X) (Kc : IsClosed K) (onGraph : K⊆S)
    (arcs : ∀ q∈K,∃ f : ℝ→X,Continuous f ∧ Injective f ∧ f 0=q ∧ ∀t,f t∈K)
    {p : X} (hp : p∈O) (pk : p∈K) :
    O⊆K := by
  obtain ⟨A,Ao,Aeq⟩ := G.each_open_edge_is_intrinsically_open_in_the_same_native_skeleton own
  obtain ⟨B,_,_⟩ := G.realInterval O own
  let e (x : O) : ℝ := (B.arc.symm ⟨x.val,subset_closure x.property⟩).val
  have eC : Continuous e :=
    continuous_subtype_val.comp (B.arc.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have eI : Injective e := by
    intro x y eq
    have t : (⟨x.val,subset_closure x.property⟩ : closure O)=⟨y.val,subset_closure y.property⟩ :=
      B.arc.symm.injective (Subtype.ext eq)
    exact Subtype.ext (congrArg (fun z : closure O=>z.val) t)
  let J := {q : O | q.val∈K}
  have Jc : IsClosed J := Kc.preimage continuous_subtype_val
  have Jo : IsOpen J := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro q qJ
    obtain ⟨f,fc,fi,f0,does⟩ := arcs q.val qJ
    have a0 : f 0∈A := by
      rw [f0]
      have z : q.val∈S∩A := Aeq.symm ▸ q.property
      exact z.2
    obtain ⟨ε,εpos,before⟩ := Metric.mem_nhds_iff.mp ((Ao.preimage fc).mem_nhds a0)
    let d := ε/2
    have dp : 0<d := by dsimp [d]; linarith
    have dr : -d≤d := by linarith
    have eq0 : (0:ℝ)∈Icc (-d) d := ⟨by linarith,dp.le⟩
    have stays (t : ℝ) (ht : t∈Icc (-d) d) : f t∈O := by
      have close : t∈ball (0:ℝ) ε := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
        exact ⟨(show -ε < -d by dsimp [d]; linarith).trans_le ht.1,
          ht.2.trans_lt (show d<ε by dsimp [d]; linarith)⟩
      exact Aeq ▸ ⟨onGraph (does t),before close⟩
    let clip (t : ℝ) : Icc (-d) d := ⟨max (-d) (min d t),le_max_left _ _,max_le dr (min_le_left _ _)⟩
    have clipC : Continuous clip := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    have reads (t : ℝ) (ht : t∈Icc (-d) d) : (clip t).val=t := by
      change max (-d) (min d t)=t
      rw [min_eq_right ht.2,max_eq_right ht.1]
    let lift (t : ℝ) : O := ⟨f (clip t).val,stays (clip t).val (clip t).property⟩
    have liftC : Continuous lift := (fc.comp (continuous_subtype_val.comp clipC)).subtype_mk _
    have lift0 : lift 0=q := Subtype.ext (by change f (clip 0).val=q.val; rw [reads 0 eq0,f0])
    let g (t : ℝ) := e (lift t)
    have gc : Continuous g := eC.comp liftC
    have gi : InjOn g (Icc (-d) d) := by
      intro x hx y hy eq
      have fr : f (clip x).val=f (clip y).val := congrArg Subtype.val (eI eq)
      rw [reads x hx,reads y hy] at fr
      exact fi fr
    obtain ⟨I,Io,here,inImage⟩ :=
      one_continuous_real_arc_injective_on_the_true_closed_interval_covers_a_neighbourhood_of_its_middle
        d dp g gc.continuousOn gi
    have near : q∈e ⁻¹' I := by change e q∈I; rwa [←lift0]
    refine Filter.mem_of_superset ((Io.preimage eC).mem_nhds near) ?_
    intro x xi
    obtain ⟨u,_,eq⟩ := inImage xi
    have changePoint : lift u=x := eI eq
    change x.val∈K
    rw [←changePoint]
    exact does (clip u).val
  let k (t : ℝ) : Icc B.left B.right :=
    ⟨max B.left (min B.right t),le_max_left _ _,max_le B.width.le (min_le_left _ _)⟩
  have kC : Continuous k := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have kread (t : Icc B.left B.right) : k t.val=t := by
    apply Subtype.ext
    change max B.left (min B.right t.val)=t.val
    rw [min_eq_right t.property.2,max_eq_right t.property.1]
  let step (t : ℝ) := (B.arc (k t)).val
  have stepC : Continuous step := continuous_subtype_val.comp (B.arc.continuous.comp kC)
  have edges : step '' Ioo B.left B.right=O := by
    calc
      _=(fun t : Icc B.left B.right=>(B.arc t).val) '' (Subtype.val ⁻¹' Ioo B.left B.right) := by
        ext y
        constructor
        · rintro ⟨t,ht,rfl⟩
          let x : Icc B.left B.right := ⟨t,Ioo_subset_Icc_self ht⟩
          exact ⟨x,ht,(congrArg (fun z=>(B.arc z).val) (kread x)).symm⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.val,hx,congrArg (fun z=>(B.arc z).val) (kread x)⟩
      _=O := B.interior_exact
  have pre : IsPreconnected O := edges ▸ isPreconnected_Ioo.image _ stepC.continuousOn
  letI : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp pre
  have full : (univ : Set O)⊆J :=
    isPreconnected_univ.subset_left_of_subset_union Jo Jc.isOpen_compl
      (Set.disjoint_left.mpr fun _ a b=>b a)
      (fun z _=>em (z∈J)) ⟨⟨p,hp⟩,mem_univ _,pk⟩
  exact fun x hx=>full (show (⟨x,hx⟩ : O)∈univ from mem_univ _)

theorem ActualNativePhysicalAngularSkeletonGraph.the_whole_actual_closed_face_boundary_is_its_finite_union_of_native_closed_edges_and_true_vertices
    {S : Set X} (G : ActualNativePhysicalAngularSkeletonGraph S)
    (K : Set X) (Kc : IsClosed K) (onGraph : K⊆S)
    (arcs : ∀ q∈K,∃ f : ℝ→X,Continuous f ∧ Injective f ∧ f 0=q ∧ ∀t,f t∈K) :
    let owned := {O∈G.edge | O⊆K}
    owned.Finite ∧ K=(K∩G.vertex)∪⋃O∈owned,closure O := by
  intro owned
  refine ⟨G.finiteEdge.subset (fun _ h=>h.1),?_⟩
  ext p
  constructor
  · intro k
    have pG := onGraph k
    rw [G.skeleton_exact] at pG
    rcases pG with v|edges
    · exact Or.inl ⟨k,v⟩
    · obtain ⟨O,hO⟩ := mem_iUnion.mp edges
      obtain ⟨own,x⟩ := mem_iUnion.mp hO
      have all := G.an_edge_touching_the_actual_closed_boundary_with_a_true_injective_arc_at_each_hit_is_wholly_on_that_boundary
        own K Kc onGraph arcs x k
      exact Or.inr (mem_iUnion.mpr ⟨O,mem_iUnion.mpr ⟨⟨own,all⟩,subset_closure x⟩⟩)
  · rintro (v|e)
    · exact v.1
    · obtain ⟨O,hO⟩ := mem_iUnion.mp e
      obtain ⟨own,x⟩ := mem_iUnion.mp hO
      exact closure_minimal own.2 Kc x

theorem the_same_actual_compact_angular_surface_is_cut_into_genuine_round_disks_whose_boundaries_attach_only_along_whole_edges
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace OriginalNativeAnglePlane Y]
    [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ Y] :
    ∃ (P : Finset Y) (D : Y→ActualOriginalNativeAngularDiscSeed Y) (r : Y→ℝ),
      ActualOriginalAngularNativeCircleArrangement P D r ∧
      ∃ Q : ActualOriginalAngularRegularPolygonCensus (⋃i:↥P,(D i.val).actualContour (r i.val)),
        let S := (⋃i:↥P,(D i.val).actualContour (r i.val))∪⋃O∈Q.original.cuts,closure O
        ∃ G : ActualNativePhysicalAngularSkeletonGraph S,
          ∀ W∈Q.original.polygons,Nonempty (ActualOriginalRoundAngularCell W) ∧
            (∀q∈W,connectedComponentIn Sᶜ q=W) ∧
            (let edges := {O∈G.edge | O⊆frontier W}
             edges.Finite ∧ frontier W=(frontier W∩G.vertex)∪⋃O∈edges,closure O) := by
  obtain ⟨P,D,r,H,Q,⟨G⟩,relations⟩ :=
    the_actual_compact_smooth_angle_surface_owns_one_finite_embedded_graph_and_attaches_its_actual_regular_polygon_cells_to_that_same_graph
      (X:=Y)
  refine ⟨P,D,r,H,Q,G,?_⟩
  intro W hw
  obtain ⟨F⟩ := Q.regularCell W hw
  obtain ⟨N⟩ := F.the_same_original_cell_has_its_own_round_disk_with_its_exact_physical_frontier
  have sub := (relations W hw).2
  have outside : frontier W⊆(⋃i:↥P,(D i.val).actualContour (r i.val)) ∪ ⋃O∈Q.original.cuts,closure O := by rw [sub]; exact inter_subset_right
  exact ⟨⟨N⟩,(relations W hw).1,
    G.the_whole_actual_closed_face_boundary_is_its_finite_union_of_native_closed_edges_and_true_vertices
      (frontier W) isClosed_frontier outside
      (fun q hq=>N.each_true_boundary_point_of_that_same_angular_cell_has_its_own_injective_physical_boundary_arc hq)⟩

theorem ActualNativePhysicalAngularSkeletonGraph.the_same_graph_is_the_finite_closed_cover_by_its_real_vertices_and_complete_closed_edges
    {S : Set X} (G : ActualNativePhysicalAngularSkeletonGraph S) :
    S=G.vertex∪⋃O∈G.edge,closure O := by
  calc
    S=G.vertex∪⋃O∈G.edge,O := G.skeleton_exact
    _=G.vertex∪⋃O∈G.edge,closure O := by
      apply le_antisymm
      · rintro x (v|edge)
        · exact Or.inl v
        · obtain ⟨W,hW⟩ := mem_iUnion.mp edge
          obtain ⟨w,z⟩ := mem_iUnion.mp hW
          exact Or.inr (mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨w,subset_closure z⟩⟩)
      · rintro x (v|edge)
        · exact Or.inl v
        · obtain ⟨W,hW⟩ := mem_iUnion.mp edge
          obtain ⟨w,z⟩ := mem_iUnion.mp hW
          by_cases inOpen : x∈W
          · exact Or.inr (mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨w,inOpen⟩⟩)
          · obtain ⟨B,bl,br⟩ := G.realInterval W w
            have et : x∈({B.start,B.finish} : Set X) := by
              rw [←(B.the_boundary_has_exactly_its_two_distinct_original_endpoints).1]
              exact ⟨z,inOpen⟩
            have e : x=B.start ∨ x=B.finish := et
            exact Or.inl (e.elim (fun b=>b.symm ▸ bl) (fun b=>b.symm ▸ br))

#print axioms ActualNativePhysicalAngularSkeletonGraph.the_same_graph_is_the_finite_closed_cover_by_its_real_vertices_and_complete_closed_edges

#print axioms the_same_actual_compact_angular_surface_is_cut_into_genuine_round_disks_whose_boundaries_attach_only_along_whole_edges

#print axioms ActualNativePhysicalAngularSkeletonGraph.each_open_edge_is_intrinsically_open_in_the_same_native_skeleton
#print axioms ActualNativePhysicalAngularSkeletonGraph.an_edge_touching_the_actual_closed_boundary_with_a_true_injective_arc_at_each_hit_is_wholly_on_that_boundary
#print axioms ActualNativePhysicalAngularSkeletonGraph.the_whole_actual_closed_face_boundary_is_its_finite_union_of_native_closed_edges_and_true_vertices
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
