import C30RSeatSpin.OriginalPhysicalTheActualClosedAngularTriangulationHasOneConnectedPhysicalTriangleDualGraphR2
import C30RSeatSpin.OriginalPhysicalTheTrueClosedAngularIncidenceSplitsAllItsEdgesIntoAnActualPrimalTreeAndTheComplementaryDualTreeR4

/-! Retain a tree-cotree division of the actual angular fan, not merely
its Euler count. The same genuine endpoint pair and both true
incident faces travel with each edge into the geometric reduction. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
universe u

variable {X K : Type*} [TopologicalSpace X]

local instance nativePhysicalEdgeDecidableEq
    (R : ActualOriginalAngularFiniteSimplicialRealization K X) : DecidableEq R.RealUnorientedEdge := Classical.decEq _

structure ActualNativeAngularTreeCotree (R : ActualOriginalAngularFiniteSimplicialRealization K X) where
  vertexStart : R.RealUnorientedEdge→R.ActiveVertex
  vertexFinish : R.RealUnorientedEdge→R.ActiveVertex
  faceFirst : R.RealUnorientedEdge→R.NativeClosedTriangle
  faceSecond : R.RealUnorientedEdge→R.NativeClosedTriangle
  vertexDistinct : ∀ e,vertexStart e≠vertexFinish e
  vertexExact : ∀ e,e.val={ (vertexStart e).val,(vertexFinish e).val }
  faceDistinct : ∀ e,faceFirst e≠faceSecond e
  faceExact : ∀ e t,e.val⊆t.val↔t=faceFirst e∨t=faceSecond e
  primal : Finset R.RealUnorientedEdge
  dual : Finset R.RealUnorientedEdge
  physicallyDisjoint : ∀ e,e∈primal→e∉dual
  allRealEdges : ∀ e,e∈primal∨e∈dual
  truePrimalWalk : ∀ x y,originalSelectedNativeWalk vertexStart vertexFinish primal x y
  trueDualWalk : ∀ x y,originalSelectedNativeWalk faceFirst faceSecond dual x y
  eachPrimalCut : ∀ e∈primal,¬originalSelectedNativeWalk vertexStart vertexFinish (primal.erase e)
    (vertexStart e) (vertexFinish e)
  eachDualCut : ∀ e∈dual,¬originalSelectedNativeWalk faceFirst faceSecond (dual.erase e)
    (faceFirst e) (faceSecond e)

private theorem nativeAngularSign_neg (q : ZMod 2) : -q=q := by
  have two : (2:ZMod 2)=0 := by decide
  have h : q+q=0 := by rw [←two_mul,two,zero_mul]
  calc -q=(-q)+0 := (add_zero _).symm
       _=(-q)+(q+q) := congrArg (fun x=>-q+x) h.symm
       _=q := by rw [←add_assoc,neg_add_cancel,zero_add]

private theorem actual_incidence_walk_relabels_each_step_into_an_actual_finite_walk
    {A : Type*} {r s : A→A→Prop} (step : ∀ x y,r x y→Relation.EqvGen s x y)
    {x y : A} (h : Relation.EqvGen r x y) : Relation.EqvGen s x y := by
  induction h with
  | rel a b h => exact step a b h
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ h => exact Relation.EqvGen.symm a b h
  | trans a b c _ _ h k => exact Relation.EqvGen.trans a b c h k

theorem ActualOriginalAngularFiniteSimplicialRealization.the_same_actual_closed_angle_retains_its_native_complementary_primal_and_dual_trees_with_all_physical_incidence
    [T2Space X] [LocallyPathConnectedSpace X] [PathConnectedSpace X] [ChartedSpace OriginalNativeAnglePlane X]
    (R : ActualOriginalAngularFiniteSimplicialRealization K X)
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃ v : NativeChain X 2,nativeDel2 X v=z)
    (two : ∀ e : R.RealUnorientedEdge,∃ c d : R.NativeClosedTriangle,c≠d ∧
      ∀ t : R.NativeClosedTriangle,e.val⊆t.val↔t=c∨t=d) :
    Nonempty (ActualNativeAngularTreeCotree R) := by
  classical
  let V := R.ActiveVertex
  let E := R.RealUnorientedEdge
  let T := R.NativeClosedTriangle
  let C := ZMod 2
  letI : Finite K := R.labelsFinite
  letI : Fintype V := Fintype.ofFinite V
  letI : Finite E := R.finiteComplex.subset (fun _ h=>h.1)
  letI : Finite T := R.finiteComplex.subset (fun _ h=>h.1)
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype T := Fintype.ofFinite T
  have ends (e : E) : ∃ a b : V,a≠b ∧ e.val={a.val,b.val} := by
    obtain ⟨a,b,ne,pair⟩ := e.property.2
    have read : ({a,b}:Set K)∈R.complex := pair ▸ e.property.1
    refine ⟨⟨a,R.everyFacePresent _ read _ ((singleton_subset_iff).2 (Or.inl rfl))⟩,
      ⟨b,R.everyFacePresent _ read _ ((singleton_subset_iff).2 (Or.inr (mem_singleton b)))⟩,?_ ,pair⟩
    exact fun h=>ne (congrArg Subtype.val h)
  choose a b ane apair using ends
  choose c d cne cpair using two
  let A := nativeFiniteAngularVertexCoboundary (K:=C) a b
  let B := nativeFiniteAngularFaceCoboundary (K:=C) c d
  have orderedEnds (e : E) (u v : V) (shape : e.val={u.val,v.val}) :
      (a e=u ∧ b e=v) ∨ (a e=v ∧ b e=u) := by
    have pair : ({(a e).val,(b e).val}:Set K)={u.val,v.val} := (apair e).symm.trans shape
    have left := pair ▸ (show (a e).val∈({(a e).val,(b e).val}:Set K) from Or.inl rfl)
    have right := pair ▸ (show (b e).val∈({(a e).val,(b e).val}:Set K) from Or.inr (mem_singleton _))
    change (a e).val=u.val ∨ (a e).val=v.val at left
    change (b e).val=u.val ∨ (b e).val=v.val at right
    rcases left with l|l <;> rcases right with r|r
    · exact (ane e (Subtype.ext (l.trans r.symm))).elim
    · exact Or.inl ⟨Subtype.ext l,Subtype.ext r⟩
    · exact Or.inr ⟨Subtype.ext l,Subtype.ext r⟩
    · exact (ane e (Subtype.ext (l.trans r.symm))).elim
  have primal (u v : V) : Relation.EqvGen (nativeFiniteAngularWalkRelation a b) u v := by
    apply actual_incidence_walk_relabels_each_step_into_an_actual_finite_walk _ (R.the_same_physical_connected_angle_has_connected_true_active_vertex_graph u v)
    intro u v he
    by_cases same : u=v
    · subst v
      exact Relation.EqvGen.refl u
    let e : E := ⟨{u.val,v.val},he,u.val,v.val,(fun h=>same (Subtype.ext h)),rfl⟩
    rcases orderedEnds e u v rfl with direct|back
    · exact Relation.EqvGen.rel _ _ ⟨e,direct⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e,back⟩)
  have extend (e : E) : ∃ t : T,e.val⊆t.val := ⟨c e,(cpair e _).2 (Or.inl rfl)⟩
  have dual (u v : T) : Relation.EqvGen (nativeFiniteAngularWalkRelation c d) u v := by
    apply actual_incidence_walk_relabels_each_step_into_an_actual_finite_walk _
      (R.the_same_closed_original_triangle_carriers_have_connected_dual_graph_through_actual_whole_edges extend u v)
    rintro p q ⟨e,ep,eq⟩
    rcases (cpair e p).1 ep with p1|p1 <;> rcases (cpair e q).1 eq with q1|q1
    · rw [p1.trans q1.symm]
      exact Relation.EqvGen.refl q
    · exact Relation.EqvGen.rel _ _ ⟨e,p1.symm,q1.symm⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e,q1.symm,p1.symm⟩)
    · rw [p1.trans q1.symm]
      exact Relation.EqvGen.refl q
  have coeff (e : E) (t : T) :
      nativeAngularScalarUnit (K:=C) (d e) t-nativeAngularScalarUnit (K:=C) (c e) t=
        if e.val⊆t.val then 1 else 0 := by
    by_cases toC : t=c e
    · have toNotD : t≠d e := fun h=>cne e (toC.symm.trans h)
      have yes := (cpair e t).2 (Or.inl toC)
      rw [if_pos yes,nativeAngularScalarUnit_of_ne toNotD]
      subst t
      simp only [nativeAngularScalarUnit,if_pos rfl,zero_sub]
      exact nativeAngularSign_neg 1
    · by_cases toD : t=d e
      · have yes := (cpair e t).2 (Or.inr toD)
        rw [if_pos yes,nativeAngularScalarUnit_of_ne toC]
        subst t
        simp [nativeAngularScalarUnit]
      · have no : ¬e.val⊆t.val := fun h=>((cpair e t).1 h).elim toC toD
        rw [if_neg no,nativeAngularScalarUnit_of_ne toC,nativeAngularScalarUnit_of_ne toD,sub_zero]
  have signOf (s : E→C) (e : E) (i j : K) (pair : e.val={i,j}) (ne : i≠j) :
      R.actualReadUnorientedEdgeSign s i j=s e := by
    have yes : ({i,j}:Set K)∈R.complex := pair ▸ e.property.1
    simp only [ActualOriginalAngularFiniteSimplicialRealization.actualReadUnorientedEdgeSign,
      dif_pos (And.intro ne yes)]
    exact congrArg s (Subtype.ext pair.symm)
  have triangleEval (s : E→C) (t : T) (x y z : K) (xy : x≠y) (xz : x≠z) (yz : y≠z)
      (shape : t.val={x,y,z}) :
      B s t=R.actualReadUnorientedEdgeSign s x y+
             R.actualReadUnorientedEdgeSign s y z+
             R.actualReadUnorientedEdgeSign s x z := by
    have all := t.property.1
    let mk (i j : K) (h : i≠j) (sub : ({i,j}:Set K)⊆t.val) : E :=
      ⟨{i,j},R.everyFacePresent t.val all _ sub,i,j,h,rfl⟩
    have xySub : ({x,y}:Set K)⊆t.val := by rw [shape]; intro i h; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto
    have yzSub : ({y,z}:Set K)⊆t.val := by rw [shape]; intro i h; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto
    have xzSub : ({x,z}:Set K)⊆t.val := by rw [shape]; intro i h; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto
    let xyE := mk x y xy xySub
    let yzE := mk y z yz yzSub
    let xzE := mk x z xz xzSub
    have eNe1 : xyE≠yzE := by
      intro eq
      have h : ({x,y}:Set K)={y,z} := congrArg Subtype.val eq
      have got := h ▸ (show x∈({x,y}:Set K) from Or.inl rfl)
      exact got.elim xy (fun e=>xz (mem_singleton_iff.mp e))
    have eNe2 : xyE≠xzE := by
      intro eq
      have h : ({x,y}:Set K)={x,z} := congrArg Subtype.val eq
      have got := h ▸ (show y∈({x,y}:Set K) from Or.inr (mem_singleton y))
      exact got.elim xy.symm (fun e=>yz (mem_singleton_iff.mp e))
    have eNe3 : yzE≠xzE := by
      intro eq
      have h : ({y,z}:Set K)={x,z} := congrArg Subtype.val eq
      have got := h ▸ (show y∈({y,z}:Set K) from Or.inl rfl)
      exact got.elim xy.symm (fun e=>yz (mem_singleton_iff.mp e))
    have exactEdges : Finset.univ.filter (fun e : E=>e.val⊆t.val)={xyE,yzE,xzE} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨p,q,pq,pair⟩ := e.property.2
        have lp : p∈({x,y,z}:Set K) := shape ▸ h (pair.symm ▸ (show p∈({p,q}:Set K) from Or.inl rfl))
        have lq : q∈({x,y,z}:Set K) := shape ▸ h (pair.symm ▸ (show q∈({p,q}:Set K) from Or.inr (mem_singleton q)))
        have swap (u v : K) : ({u,v}:Set K)={v,u} := by ext i; simp only [mem_insert_iff,mem_singleton_iff,or_comm]
        change p=x ∨ p=y ∨ p=z at lp
        change q=x ∨ q=y ∨ q=z at lq
        rcases lp with p0|p0|p0 <;> rcases lq with q0|q0|q0 <;> rw [p0,q0] at pair
        · exact (pq (p0.trans q0.symm)).elim
        · exact Or.inl (Subtype.ext pair)
        · exact Or.inr (Or.inr (Subtype.ext pair))
        · exact Or.inl (Subtype.ext (pair.trans (swap _ _)))
        · exact (pq (p0.trans q0.symm)).elim
        · exact Or.inr (Or.inl (Subtype.ext pair))
        · exact Or.inr (Or.inr (Subtype.ext (pair.trans (swap _ _))))
        · exact Or.inr (Or.inl (Subtype.ext (pair.trans (swap _ _))))
        · exact (pq (p0.trans q0.symm)).elim
      · rintro (rfl|rfl|rfl)
        · exact xySub
        · exact yzSub
        · exact xzSub
    change (∑ e : E,s e • (nativeAngularScalarUnit (K:=C) (d e)-nativeAngularScalarUnit (K:=C) (c e))) t=_
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,coeff]
    rw [show (∑ e : E,s e*(if e.val⊆t.val then 1 else 0))=
        ∑ e ∈ Finset.univ.filter (fun e : E=>e.val⊆t.val),s e by
          simp [Finset.sum_filter,mul_ite]]
    rw [exactEdges,Finset.sum_insert (by simp [eNe1,eNe2]),Finset.sum_insert (by simp [eNe3]),Finset.sum_singleton]
    rw [signOf s xyE x y rfl xy,signOf s yzE y z rfl yz,signOf s xzE x z rfl xz]
    abel
  have subEither (h : V→C) (e : E) (u v : V) (pair : e.val={u.val,v.val}) :
      A h e=h v-h u := by
    change h (b e)-h (a e)=_
    rcases orderedEnds e u v pair with q|q
    · rw [q.1,q.2]
    · rw [q.1,q.2,sub_eq_add_neg,sub_eq_add_neg,nativeAngularSign_neg,nativeAngularSign_neg]
      exact add_comm _ _
  have exactness (s : E→C) : B s=0↔∃ h : V→C,A h=s := by
    constructor
    · intro zero
      have cycle (x y z : K) (xy : x≠y) (yz : y≠z) (xz : x≠z)
          (record : ({x,y,z}:Set K)∈R.complex) :
          R.actualReadUnorientedEdgeSign s x y+R.actualReadUnorientedEdgeSign s y z=R.actualReadUnorientedEdgeSign s x z := by
        let t : T := ⟨{x,y,z},record,x,y,z,xy,xz,yz,rfl⟩
        have h : B s t=0 := congrFun zero t
        rw [triangleEval s t x y z xy xz yz rfl] at h
        calc
          _=(R.actualReadUnorientedEdgeSign s x y+R.actualReadUnorientedEdgeSign s y z+
            R.actualReadUnorientedEdgeSign s x z)+(-R.actualReadUnorientedEdgeSign s x z) := by abel
          _=_ := by rw [h,zero_add,nativeAngularSign_neg]
      obtain ⟨h,values⟩ := R.the_same_original_mod_two_filling_makes_each_closed_unoriented_physical_edge_cochain_a_vertex_difference
        filled s cycle
      exact ⟨fun v=>h v.val,funext (fun e=>values e _ _ (apair e))⟩
    · rintro ⟨h,rfl⟩
      funext t
      obtain ⟨x,y,z,xy,xz,yz,shape⟩ := t.property.2
      have mark (i : K) (hi : i∈t.val) : ({i}:Set K)∈R.complex :=
        R.everyFacePresent t.val t.property.1 _ (singleton_subset_iff.mpr hi)
      let x0 : V := ⟨x,mark x (shape.symm ▸ Or.inl rfl)⟩
      let y0 : V := ⟨y,mark y (shape.symm ▸ Or.inr (Or.inl rfl))⟩
      let z0 : V := ⟨z,mark z (shape.symm ▸ Or.inr (Or.inr (mem_singleton z)))⟩
      have side (u v : V) (ne : u.val≠v.val) (sub : ({u.val,v.val}:Set K)⊆t.val) :
          R.actualReadUnorientedEdgeSign (A h) u.val v.val=h v-h u := by
        let e : E := ⟨{u.val,v.val},R.everyFacePresent t.val t.property.1 _ sub,u.val,v.val,ne,rfl⟩
        rw [signOf (A h) e u.val v.val rfl ne]
        exact subEither h e u v rfl
      have a1 := side x0 y0 xy (by rw [shape]; intro i h; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto)
      have a2 := side y0 z0 yz (by rw [shape]; intro i h; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto)
      have a3 := side x0 z0 xz (by rw [shape]; intro i h; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto)
      change R.actualReadUnorientedEdgeSign (A h) x y=h y0-h x0 at a1
      change R.actualReadUnorientedEdgeSign (A h) y z=h z0-h y0 at a2
      change R.actualReadUnorientedEdgeSign (A h) x z=h z0-h x0 at a3
      rw [triangleEval (A h) t x y z xy xz yz shape,a1,a2,a3]
      change (h y0-h x0)+(h z0-h y0)+(h z0-h x0)=0
      calc
        _=(h z0-h x0)+(h z0-h x0) := by abel
        _=0 := by
          have h : (2:ZMod 2)=0 := by decide
          rw [←two_mul,show (2:C)=0 from h,zero_mul]
  obtain ⟨P,Q,split,whole,pc,qc,pr,qr⟩ :=
    every_actual_closed_finite_wire_incidence_with_middle_exactness_partitions_its_whole_edge_set_into_the_primal_tree_and_its_dual_tree
      a b c d primal dual exactness
  refine ⟨⟨a,b,c,d,ane,apair,cne,cpair,P,Q,?_ ,?_ ,pc,qc,pr,qr⟩⟩
  · exact fun _ h r=>Finset.disjoint_left.mp split h r
  · intro e
    have h : e∈P∪Q := whole.symm ▸ Finset.mem_univ e
    exact Finset.mem_union.mp h

#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_same_actual_closed_angle_retains_its_native_complementary_primal_and_dual_trees_with_all_physical_incidence
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
