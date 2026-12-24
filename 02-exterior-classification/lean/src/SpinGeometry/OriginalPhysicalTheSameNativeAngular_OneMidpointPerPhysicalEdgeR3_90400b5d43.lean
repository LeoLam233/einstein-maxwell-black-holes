import C30RSeatSpin.OriginalPhysicalEachNativeAngularGraphEdgeIsAttachedAsAWholeOrMissesTheSameActualClosedFaceBoundaryR5
import Mathlib.Topology.LocallyFinite

/-! Split each true edge at its own midpoint and put hat coordinates on
its two resulting subedges. Two physical edges can share endpoints
without acquiring the same edge identifier. The charts agree at the
actual vertices, and the coordinate map is continuous on the actual
compact embedded skeleton and distinguishes its points. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {S : Set X} {G : ActualNativePhysicalAngularSkeletonGraph S}

abbrev ActualNativeAngularWireNode (G : ActualNativePhysicalAngularSkeletonGraph S) :=
  (↥G.vertex) ⊕ (↥G.edge)

def actualNativeWireCoordinateUnit {I : Type*} (x : I) : I→ℝ := by
  classical
  exact fun y=>if y=x then 1 else 0

@[simp] theorem actualNativeWireCoordinateUnit_self {I : Type*} (i : I) :
    actualNativeWireCoordinateUnit i i=1 := by
  classical
  simp [actualNativeWireCoordinateUnit]

theorem actualNativeWireCoordinateUnit_of_ne {I : Type*} {i j : I} (h : j≠i) :
    actualNativeWireCoordinateUnit i j=0 := by
  classical
  simp [actualNativeWireCoordinateUnit,h]

structure ActualNativeAngularWireCatalogue (G : ActualNativePhysicalAngularSkeletonGraph S) where
  band : ∀ i : ↥G.edge,ActualNativePhysicalAngularGraphEdge i.val
  left_mem : ∀i,(band i).start∈G.vertex
  right_mem : ∀i,(band i).finish∈G.vertex

def ActualNativePhysicalAngularSkeletonGraph.actual_native_wire_catalogue
    (G : ActualNativePhysicalAngularSkeletonGraph S) : ActualNativeAngularWireCatalogue G :=
  ⟨fun i=>Classical.choose (G.realInterval i.val i.property),
    fun i=>(Classical.choose_spec (G.realInterval i.val i.property)).1,
    fun i=>(Classical.choose_spec (G.realInterval i.val i.property)).2⟩

namespace ActualNativeAngularWireCatalogue

variable (W : ActualNativeAngularWireCatalogue G)

def leftNode (i : ↥G.edge) : ActualNativeAngularWireNode G :=
  Sum.inl ⟨(W.band i).start,W.left_mem i⟩

def rightNode (i : ↥G.edge) : ActualNativeAngularWireNode G :=
  Sum.inl ⟨(W.band i).finish,W.right_mem i⟩

def midNode (_W : ActualNativeAngularWireCatalogue G) (i : ↥G.edge) : ActualNativeAngularWireNode G := Sum.inr i

def vertexPoint (_W : ActualNativeAngularWireCatalogue G) (v : ↥G.vertex) : S :=
  ⟨v.val,(Set.ext_iff.mp G.skeleton_exact v.val).2 (Or.inl v.property)⟩

def point (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right) : S :=
  ⟨((W.band i).arc t).val,
    (Set.ext_iff.mp G.the_same_graph_is_the_finite_closed_cover_by_its_real_vertices_and_complete_closed_edges
      ((W.band i).arc t).val).2
      (Or.inr (mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨i.property,((W.band i).arc t).property⟩⟩))⟩

def leftT (i : ↥G.edge) : Icc (W.band i).left (W.band i).right :=
  ⟨(W.band i).left,le_rfl,(W.band i).width.le⟩

def rightT (i : ↥G.edge) : Icc (W.band i).left (W.band i).right :=
  ⟨(W.band i).right,(W.band i).width.le,le_rfl⟩

def ratio (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right) : ℝ :=
  (t.val-(W.band i).left)/((W.band i).right-(W.band i).left)

def weights (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right) (n : ActualNativeAngularWireNode G) : ℝ :=
  let u := W.ratio i t
  max 0 (1-2*u)*actualNativeWireCoordinateUnit (W.leftNode i) n+
    min (2*u) (2-2*u)*actualNativeWireCoordinateUnit (W.midNode i) n+
    max 0 (2*u-1)*actualNativeWireCoordinateUnit (W.rightNode i) n

theorem left_ne_right (i : ↥G.edge) : W.leftNode i≠W.rightNode i := by
  intro eq
  have v := Sum.inl.inj eq
  exact ((W.band i).the_boundary_has_exactly_its_two_distinct_original_endpoints).2
    (congrArg (fun z : ↥G.vertex=>z.val) v)

theorem edge_parameter_is_open_exactly_in_its_original_edge (i : ↥G.edge)
    (t : Icc (W.band i).left (W.band i).right) :
    (W.point i t).val∈i.val ↔ t.val∈Ioo (W.band i).left (W.band i).right := by
  change ((W.band i).arc t).val∈i.val ↔ _
  have reads := Set.ext_iff.mp (W.band i).interior_exact ((W.band i).arc t).val
  constructor
  · intro h
    obtain ⟨u,uh,eq⟩ := reads.2 h
    have e : u=t := (W.band i).arc.injective (Subtype.ext eq)
    rwa [←e]
  · exact fun h=>reads.1 ⟨t,h,rfl⟩

theorem the_only_parameters_mapping_to_a_genuine_vertex_are_the_two_same_endpoint_parameters
    (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right)
    (atVertex : (W.point i t).val∈G.vertex) :
    t=W.leftT i ∨ t=W.rightT i := by
  by_cases eq : t.val=(W.band i).left
  · exact Or.inl (Subtype.ext eq)
  by_cases eq' : t.val=(W.band i).right
  · exact Or.inr (Subtype.ext eq')
  have between : t.val∈Ioo (W.band i).left (W.band i).right :=
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm eq),lt_of_le_of_ne t.property.2 eq'⟩
  exact (Set.disjoint_left.mp (G.verticesOffInteriors i.val i.property)
    ((W.edge_parameter_is_open_exactly_in_its_original_edge i t).2 between) atVertex).elim

theorem the_true_nonvertex_point_of_a_closed_edge_lies_in_its_open_original_edge
    (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right)
    (h : (W.point i t).val∉G.vertex) : (W.point i t).val∈i.val := by
  by_contra outside
  have endSet : (W.point i t).val∈({(W.band i).start,(W.band i).finish} : Set X) := by
    rw [←((W.band i).the_boundary_has_exactly_its_two_distinct_original_endpoints).1]
    exact ⟨((W.band i).arc t).property,outside⟩
  have ends : (W.point i t).val=(W.band i).start ∨ (W.point i t).val=(W.band i).finish := endSet
  exact h (ends.elim (fun e=>e.symm ▸ W.left_mem i) (fun e=>e.symm ▸ W.right_mem i))

theorem weights_left (i : ↥G.edge) :
    W.weights i (W.leftT i)=actualNativeWireCoordinateUnit (W.leftNode i) := by
  have v : W.ratio i (W.leftT i)=0 := by simp [ratio,leftT]
  funext n
  simp [weights,v]

theorem weights_right (i : ↥G.edge) :
    W.weights i (W.rightT i)=actualNativeWireCoordinateUnit (W.rightNode i) := by
  have h : (W.band i).right-(W.band i).left≠0 := (sub_pos.mpr (W.band i).width).ne'
  have v : W.ratio i (W.rightT i)=1 := by simp [ratio,rightT,h]
  funext n
  norm_num [weights,v]

theorem weights_continuous (i : ↥G.edge) (n : ActualNativeAngularWireNode G) :
    Continuous (fun t : Icc (W.band i).left (W.band i).right=>W.weights i t n) := by
  have rc : Continuous (W.ratio i) :=
    (continuous_subtype_val.sub continuous_const).div_const _
  unfold weights
  fun_prop

theorem weights_mid_positive (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right)
    (inside : (W.point i t).val∈i.val) :
    0<W.weights i t (W.midNode i) := by
  have between := (W.edge_parameter_is_open_exactly_in_its_original_edge i t).1 inside
  have dp := sub_pos.mpr (W.band i).width
  have hl : 0<W.ratio i t := div_pos (sub_pos.mpr between.1) dp
  have hh : W.ratio i t<1 := (div_lt_one dp).mpr (sub_lt_sub_right between.2 _)
  have zl : actualNativeWireCoordinateUnit (W.leftNode i) (W.midNode i)=0 :=
    actualNativeWireCoordinateUnit_of_ne (by unfold leftNode midNode; intro h; cases h)
  have zr : actualNativeWireCoordinateUnit (W.rightNode i) (W.midNode i)=0 :=
    actualNativeWireCoordinateUnit_of_ne (by unfold rightNode midNode; intro h; cases h)
  unfold weights
  simp only [zl,zr,mul_zero,zero_add,add_zero,actualNativeWireCoordinateUnit_self,mul_one]
  exact lt_min (by linarith) (by linarith)

theorem weights_other_mid_is_zero (i j : ↥G.edge) (ne : i≠j)
    (t : Icc (W.band i).left (W.band i).right) :
    W.weights i t (W.midNode j)=0 := by
  have zl : actualNativeWireCoordinateUnit (W.leftNode i) (W.midNode j)=0 :=
    actualNativeWireCoordinateUnit_of_ne (by unfold leftNode midNode; intro h; cases h)
  have zm : actualNativeWireCoordinateUnit (W.midNode i) (W.midNode j)=0 :=
    actualNativeWireCoordinateUnit_of_ne (fun e=>ne (Sum.inr.inj e).symm)
  have zr : actualNativeWireCoordinateUnit (W.rightNode i) (W.midNode j)=0 :=
    actualNativeWireCoordinateUnit_of_ne (by unfold rightNode midNode; intro h; cases h)
  simp only [weights,zl,zm,zr,mul_zero,zero_add]

theorem weights_read_the_true_parameter_in_each_actual_edge (i : ↥G.edge)
    (t : Icc (W.band i).left (W.band i).right) :
    W.weights i t (W.rightNode i)-W.weights i t (W.leftNode i)=2*W.ratio i t-1 := by
  have zrl := actualNativeWireCoordinateUnit_of_ne (W.left_ne_right i)
  have zlr := actualNativeWireCoordinateUnit_of_ne (W.left_ne_right i).symm
  have zml : actualNativeWireCoordinateUnit (W.midNode i) (W.leftNode i)=0 :=
    actualNativeWireCoordinateUnit_of_ne (by unfold leftNode midNode; intro h; cases h)
  have zmr : actualNativeWireCoordinateUnit (W.midNode i) (W.rightNode i)=0 :=
    actualNativeWireCoordinateUnit_of_ne (by unfold rightNode midNode; intro h; cases h)
  unfold weights
  simp only [zrl,zlr,zml,zmr,actualNativeWireCoordinateUnit_self,mul_zero,zero_add,add_zero,mul_one]
  rcases le_total 0 (2*W.ratio i t-1) with h|h
  · rw [max_eq_right h,max_eq_left (by linarith only [h])]
    ring
  · rw [max_eq_left h,max_eq_right (by linarith only [h])]
    ring

theorem every_point_of_the_same_graph_is_its_native_vertex_or_its_own_open_edge_parameter (x : S) :
    (∃ v : ↥G.vertex,W.vertexPoint v=x) ∨
      ∃ i : ↥G.edge,∃t : Icc (W.band i).left (W.band i).right,
        W.point i t=x ∧ x.val∈i.val := by
  have seen := (Set.ext_iff.mp G.skeleton_exact x.val).1 x.property
  rcases seen with v|e
  · exact Or.inl ⟨⟨x.val,v⟩,Subtype.ext rfl⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp e
    obtain ⟨own,point⟩ := mem_iUnion.mp hi
    let I : ↥G.edge := ⟨i,own⟩
    let y : closure i := ⟨x.val,subset_closure point⟩
    let t := (W.band I).arc.symm y
    have h : (W.band I).arc t=y := (W.band I).arc.apply_symm_apply y
    exact Or.inr ⟨I,t,Subtype.ext (congrArg (fun s : closure i=>s.val) h),point⟩

theorem at_each_original_skeleton_point_one_weight_reads_all_native_edge_and_vertex_presentations
    (x : S) :
    ∃ a : ActualNativeAngularWireNode G→ℝ,
      (∀v : ↥G.vertex,W.vertexPoint v=x→a=actualNativeWireCoordinateUnit (Sum.inl v)) ∧
      (∀i : ↥G.edge,∀t : Icc (W.band i).left (W.band i).right,W.point i t=x→a=W.weights i t) := by
  rcases W.every_point_of_the_same_graph_is_its_native_vertex_or_its_own_open_edge_parameter x with
    ⟨v,hv⟩|⟨i,t,eq,xo⟩
  · refine ⟨actualNativeWireCoordinateUnit (Sum.inl v),?_ ,?_⟩
    · intro u hu
      have vU : v=u := Subtype.ext (congrArg (fun z : S=>z.val) (hv.trans hu.symm))
      rw [vU]
    · intro i t h
      have atV : (W.point i t).val∈G.vertex := by rw [h,←hv]; exact v.property
      rcases W.the_only_parameters_mapping_to_a_genuine_vertex_are_the_two_same_endpoint_parameters i t atV with l|r
      · subst t
        rw [W.weights_left]
        have atLeft : v.val=(W.band i).start := congrArg (fun z : S=>z.val) (hv.trans h.symm)
        exact congrArg actualNativeWireCoordinateUnit (congrArg Sum.inl (Subtype.ext atLeft))
      · subst t
        rw [W.weights_right]
        have atRight : v.val=(W.band i).finish := congrArg (fun z : S=>z.val) (hv.trans h.symm)
        exact congrArg actualNativeWireCoordinateUnit (congrArg Sum.inl (Subtype.ext atRight))
  · have notV : x.val∉G.vertex := Set.disjoint_left.mp (G.verticesOffInteriors i.val i.property) xo
    refine ⟨W.weights i t,?_ ,?_⟩
    · intro v hv
      exact (notV (hv ▸ v.property)).elim
    · intro j u hu
      have jO : x.val∈j.val := by
        rw [←hu]
        exact W.the_true_nonvertex_point_of_a_closed_edge_lies_in_its_open_original_edge j u
          (by rwa [hu])
      have ej : i=j := by
        by_contra n
        have h : i.val≠j.val := fun e=>n (Subtype.ext e)
        exact Set.disjoint_left.mp (G.differentEdges i.property j.property h) xo jO
      subst j
      have e : t=u := (W.band i).arc.injective
        (Subtype.ext (congrArg (fun z : S=>z.val) (eq.trans hu.symm)))
      rw [e]

end ActualNativeAngularWireCatalogue

structure ActualNativeAngularSkeletonBarycentricMap (W : ActualNativeAngularWireCatalogue G) where
  coordinate : S→ActualNativeAngularWireNode G→ℝ
  coordinate_continuous : Continuous coordinate
  coordinate_injective : Injective coordinate
  vertex_exact : ∀ v,coordinate (W.vertexPoint v)=actualNativeWireCoordinateUnit (Sum.inl v)
  edge_exact : ∀ i t,coordinate (W.point i t)=W.weights i t

theorem ActualNativeAngularWireCatalogue.the_actual_graph_has_its_one_continuous_injective_barycentric_map_with_each_actual_midpoint_retained
    (W : ActualNativeAngularWireCatalogue G) :
    Nonempty (ActualNativeAngularSkeletonBarycentricMap W) := by
  classical
  choose coordinate vRead eRead using W.at_each_original_skeleton_point_one_weight_reads_all_native_edge_and_vertex_presentations
  have vExact (v : ↥G.vertex) := vRead (W.vertexPoint v) v rfl
  have eExact (i : ↥G.edge) (t : Icc (W.band i).left (W.band i).right) := eRead (W.point i t) i t rfl
  have con : Continuous coordinate := continuous_pi (fun n=>by
    let N := Option (↥G.edge)
    let pieces : N→Set S
      | none=>Subtype.val ⁻¹' G.vertex
      | some i=>Subtype.val ⁻¹' closure i.val
    letI : Fintype ↥G.edge := G.finiteEdge.fintype
    letI : Finite N := inferInstance
    have pc (i : N) : IsClosed (pieces i) := by
      cases i
      · exact G.finiteVertex.isClosed.preimage continuous_subtype_val
      · exact isClosed_closure.preimage continuous_subtype_val
    have cover : (⋃ i:N,pieces i)=univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      have seen := (Set.ext_iff.mp G.the_same_graph_is_the_finite_closed_cover_by_its_real_vertices_and_complete_closed_edges x.val).1 x.property
      rcases seen with vertex|edge
      · exact mem_iUnion.mpr ⟨none,vertex⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp edge
        obtain ⟨own,event⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨some ⟨i,own⟩,event⟩
    have piecesContinuous (i : N) : ContinuousOn (fun x : S=>coordinate x n) (pieces i) := by
      cases i with
      | none =>
        have finite : (pieces none).Finite :=
          G.finiteVertex.preimage Subtype.val_injective.injOn
        exact finite.continuousOn _
      | some i =>
        rw [continuousOn_iff_continuous_domRestrict]
        let reader (x : pieces (some i)) : closure i.val := ⟨x.val.val,x.property⟩
        have readerC : Continuous reader :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        let rc x := (W.band i).arc.symm (reader x)
        have fc : Continuous (fun x : pieces (some i)=>W.weights i (rc x) n) :=
          (W.weights_continuous i n).comp ((W.band i).arc.symm.continuous.comp readerC)
        have same : (fun x : pieces (some i)=>W.weights i (rc x) n) =
            (pieces (some i)).domRestrict (fun z : S=>coordinate z n) := by
          funext x
          have original : W.point i (rc x)=x.val :=
            Subtype.ext (congrArg (fun z : closure i.val=>z.val) ((W.band i).arc.apply_symm_apply (reader x)))
          exact congrFun (eRead x.val i _ original).symm n
        rwa [same] at fc
    have loc : LocallyFinite pieces := fun _=>⟨univ,univ_mem,Set.toFinite _⟩
    have how := loc.continuousOn_iUnion pc piecesContinuous
    rw [cover] at how
    exact continuousOn_univ.mp how)
  have inj : Injective coordinate := by
    intro x y xy
    rcases W.every_point_of_the_same_graph_is_its_native_vertex_or_its_own_open_edge_parameter x with
      ⟨v,hv⟩|⟨i,t,hit,xEdge⟩
    · rcases W.every_point_of_the_same_graph_is_its_native_vertex_or_its_own_open_edge_parameter y with
        ⟨u,hu⟩|⟨j,s,hs,yEdge⟩
      · have a := (vRead x v hv).symm.trans (xy.trans (vRead y u hu))
        by_cases h : v=u
        · rw [←hv,←hu,h]
        · have no := actualNativeWireCoordinateUnit_of_ne (show Sum.inl v ≠ (Sum.inl u : ActualNativeAngularWireNode G)
            from fun e=>h (Sum.inl.inj e))
          have r := congrFun a (Sum.inl v)
          rw [actualNativeWireCoordinateUnit_self,no] at r
          exact (one_ne_zero r).elim
      · have a := congrFun ((vRead x v hv).symm.trans (xy.trans (eRead y j s hs))) (W.midNode j)
        have no : actualNativeWireCoordinateUnit (Sum.inl v) (W.midNode j)=0 :=
          actualNativeWireCoordinateUnit_of_ne (by unfold ActualNativeAngularWireCatalogue.midNode; intro h; cases h)
        rw [no] at a
        have p := W.weights_mid_positive j s (hs.symm ▸ yEdge)
        exact ((ne_of_gt p) a.symm).elim
    · rcases W.every_point_of_the_same_graph_is_its_native_vertex_or_its_own_open_edge_parameter y with
        ⟨v,hv⟩|⟨j,s,hs,yEdge⟩
      · have a := congrFun ((eRead x i t hit).symm.trans (xy.trans (vRead y v hv))) (W.midNode i)
        have no : actualNativeWireCoordinateUnit (Sum.inl v) (W.midNode i)=0 :=
          actualNativeWireCoordinateUnit_of_ne (by unfold ActualNativeAngularWireCatalogue.midNode; intro h; cases h)
        rw [no] at a
        exact ((ne_of_gt (W.weights_mid_positive i t (hit.symm ▸ xEdge))) a).elim
      · have same := (eRead x i t hit).symm.trans (xy.trans (eRead y j s hs))
        by_cases equal : i=j
        · subst j
          have rend := congrFun same (W.rightNode i)
          have lend := congrFun same (W.leftNode i)
          have tEq := W.weights_read_the_true_parameter_in_each_actual_edge i t
          have sEq := W.weights_read_the_true_parameter_in_each_actual_edge i s
          have read : W.ratio i t=W.ratio i s := by linarith only [rend,lend,tEq,sEq]
          have ta : t=s := by
            apply Subtype.ext
            change (t.val-(W.band i).left)/((W.band i).right-(W.band i).left)=
              (s.val-(W.band i).left)/((W.band i).right-(W.band i).left) at read
            have e := (div_left_inj' (sub_pos.mpr (W.band i).width).ne').mp read
            linarith only [e]
          exact hit.symm.trans ((congrArg (W.point i) ta).trans hs)
        · have endVal := congrFun same (W.midNode i)
          rw [W.weights_other_mid_is_zero j i (Ne.symm equal) s] at endVal
          exact ((ne_of_gt (W.weights_mid_positive i t (hit.symm ▸ xEdge))) endVal).elim
  exact ⟨⟨coordinate,con,inj,vExact,eExact⟩⟩

#print axioms ActualNativeAngularWireCatalogue.edge_parameter_is_open_exactly_in_its_original_edge
#print axioms ActualNativeAngularWireCatalogue.at_each_original_skeleton_point_one_weight_reads_all_native_edge_and_vertex_presentations
#print axioms ActualNativeAngularWireCatalogue.the_actual_graph_has_its_one_continuous_injective_barycentric_map_with_each_actual_midpoint_retained
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
