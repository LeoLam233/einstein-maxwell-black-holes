import C30RSeatSpin.OriginalPhysicalThePuncturedNativeAngularVertexLinkRetainsItsOwnFiniteSimplicialCarrierWithoutRechoosingGeometryR2
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! An angular link is one actual cycle, not just a finite quotient.
Its genuine local valence is paid by the original two distinct
triangles at each old physical edge. The stock cycle theorem then
preserves the entire original graph, including all links of labels. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology SimpleGraph
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

def actualNativeUndirectedPrimalGraph : SimpleGraph R.ActiveVertex where
  Adj := fun a b=>a≠b ∧ R.actualOriginalPrimalEdge a b
  symm := by
    constructor
    rintro a b ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    change ({b.val,a.val}:Set K)∈R.complex
    have e : ({b.val,a.val}:Set K)={a.val,b.val} := by
      ext z
      simp only [mem_insert_iff,mem_singleton_iff,or_comm]
    rwa [e]
  loopless := ⟨fun _ h=>h.1 rfl⟩

private theorem relabel_native_primal_walk_as_actual_graph_reachability
    {a b : R.ActiveVertex} (P : Relation.EqvGen R.actualOriginalPrimalEdge a b) :
    R.actualNativeUndirectedPrimalGraph.Reachable a b := by
  induction P with
  | rel x y h =>
    by_cases e : x=y
    · subst y
      exact ⟨.nil⟩
    · exact (show R.actualNativeUndirectedPrimalGraph.Adj x y from ⟨e,h⟩).reachable
  | refl x => exact ⟨.nil⟩
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h k => exact h.trans k

private theorem actual_t2_two_original_triangle_labels_have_a_unique_third_original_label
    {t : R.NativeClosedTriangle} {a b : K}
    (ab : a≠b) (ha : a∈t.val) (hb : b∈t.val) :
    ∃ c : K,c≠a ∧ c≠b ∧ t.val={a,b,c} := by
  classical
  letI : Finite K := R.labelsFinite
  obtain ⟨p,q,r,pq,pr,qr,shape⟩ := t.property.2
  have size : t.val.ncard=3 := by
    rw [shape,Set.ncard_insert_of_notMem (by
      intro k
      change p=q∨p=r at k
      exact k.elim pq pr),Set.ncard_pair qr]
  have neither : ¬t.val⊆({a,b}:Set K) := by
    intro h
    have eq := Set.ncard_mono h
    rw [size,Set.ncard_pair ab] at eq
    omega
  obtain ⟨c,ct,hc⟩ := Set.not_subset.mp neither
  have ca : c≠a := fun h=>hc (Or.inl h)
  have cb : c≠b := fun h=>hc (Or.inr h)
  have all : ({a,b,c}:Set K)⊆t.val := by
    intro i hi
    change i=a∨i=b∨i=c at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have n : ({a,b,c}:Set K).ncard=3 := by
    rw [Set.ncard_insert_of_notMem (by
      intro k
      change a=b∨a=c at k
      exact k.elim ab ca.symm),Set.ncard_pair cb.symm]
  exact ⟨c,ca,cb,(Set.eq_of_subset_of_ncard_le all (size.trans n.symm).le).symm⟩

theorem the_actual_native_vertex_link_realization_has_one_graph_with_exactly_two_true_neighbors_at_each_of_its_original_labels
    (D : ActualNativeAngularTreeCotree R) (v : R.ActiveVertex)
    (L : ActualOriginalAngularFiniteSimplicialRealization K (R.nativeOriginalLink v))
    (lc : L.complex=R.actualNativeOriginalVertexLinkComplex v) (j : L.ActiveVertex) :
    ∃ p q : L.ActiveVertex,p≠q ∧ L.actualNativeUndirectedPrimalGraph.neighborSet j={p,q} := by
  classical
  have jIn : ({j.val}:Set K)∈R.actualNativeOriginalVertexLinkComplex v :=
    Eq.mp (congrArg (fun A : Set (Set K)=>({j.val}:Set K)∈A) lc) j.property
  have vj : v.val≠j.val := fun h=>jIn.1 h
  let e : R.RealUnorientedEdge := ⟨{v.val,j.val},jIn.2,v.val,j.val,vj,rfl⟩
  let t := D.faceFirst e
  let u := D.faceSecond e
  have eT := (D.faceExact e t).2 (Or.inl rfl)
  have eU := (D.faceExact e u).2 (Or.inr rfl)
  obtain ⟨a,av,aj,ta⟩ := R.actual_t2_two_original_triangle_labels_have_a_unique_third_original_label
    vj (eT (Or.inl rfl)) (eT (Or.inr rfl))
  obtain ⟨b,bv,bj,ub⟩ := R.actual_t2_two_original_triangle_labels_have_a_unique_third_original_label
    vj (eU (Or.inl rfl)) (eU (Or.inr rfl))
  have addVertex (p : K) (pv : p≠v.val) (pj : p≠j.val)
      (s : R.NativeClosedTriangle) (shape : s.val={v.val,j.val,p}) :
      ∃ k : L.ActiveVertex,k.val=p ∧ L.actualNativeUndirectedPrimalGraph.Adj j k := by
    have f : ({p}:Set K)∈R.actualNativeOriginalVertexLinkComplex v := by
      refine ⟨pv.symm, R.everyFacePresent s.val s.property.1 _ ?_⟩
      rw [shape]
      rintro i (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    let k : L.ActiveVertex :=
      ⟨p,Eq.mpr (congrArg (fun A : Set (Set K)=>({p}:Set K)∈A) lc) f⟩
    have h : ({j.val,k.val}:Set K)∈R.actualNativeOriginalVertexLinkComplex v := by
      refine ⟨?_,?_⟩
      · rintro (the|the)
        · exact vj the
        · exact pv.symm the
      · exact shape ▸ s.property.1
    exact ⟨k,rfl,fun h=>pj (congrArg Subtype.val h).symm,
      Eq.mpr (congrArg (fun A : Set (Set K)=>({j.val,k.val}:Set K)∈A) lc) h⟩
  obtain ⟨p,pa,hp⟩ := addVertex a av aj t ta
  obtain ⟨q,qb,hq⟩ := addVertex b bv bj u ub
  refine ⟨p,q,?_ ,?_⟩
  · intro eq
    have same := pa.symm.trans ((congrArg Subtype.val eq).trans qb)
    have sh : ({v.val,j.val,a}:Set K)={v.val,j.val,b} := by rw [same]
    exact D.faceDistinct e (Subtype.ext (ta.trans (sh.trans ub.symm)))
  · ext k
    constructor
    · intro live
      have s : ({j.val,k.val}:Set K)∈R.actualNativeOriginalVertexLinkComplex v :=
        Eq.mp (congrArg (fun A : Set (Set K)=>({j.val,k.val}:Set K)∈A) lc) live.2
      have vk : v.val≠k.val := fun h=>s.1 (Or.inr h)
      have jk : j.val≠k.val := fun h=>live.1 (Subtype.ext h)
      let chart : R.NativeClosedTriangle := ⟨{v.val,j.val,k.val},s.2,v.val,j.val,k.val,vj,vk,jk,rfl⟩
      have covers : e.val⊆chart.val := by
        intro i hi
        change i=v.val∨i=j.val at hi
        exact hi.elim Or.inl (fun h=>Or.inr (Or.inl h))
      have same (c : K) (f : R.NativeClosedTriangle) (sh : f.val={v.val,j.val,c}) (eq : chart=f) :
          k.val=c := by
        have hm : k.val∈f.val := (congrArg Subtype.val eq) ▸ (show k.val∈chart.val from Or.inr (Or.inr rfl))
        rw [sh] at hm
        change k.val=v.val∨k.val=j.val∨k.val=c at hm
        exact (hm.resolve_left vk.symm).resolve_left jk.symm
      rcases (D.faceExact e chart).1 covers with ht|hu
      · exact Or.inl (Subtype.ext ((same a t ta ht).trans pa.symm))
      · exact Or.inr (Subtype.ext ((same b u ub hu).trans qb.symm))
    · rintro (rfl|rfl)
      · exact hp
      · exact hq

theorem the_same_original_native_vertex_link_is_one_entire_actual_cycle_with_the_parent_coordinates
    [T2Space X] [ChartedSpace OriginalNativeAnglePlane X]
    (D : ActualNativeAngularTreeCotree R) (v : R.ActiveVertex) :
    ∃ L : ActualOriginalAngularFiniteSimplicialRealization K (R.nativeOriginalLink v),
      L.complex=R.actualNativeOriginalVertexLinkComplex v ∧
      (∀x,(L.sameCarrier x).val=(R.sameCarrier x.val).val) ∧
      ∃ start : L.ActiveVertex,∃ p : L.actualNativeUndirectedPrimalGraph.Walk start start,
        p.IsCycle ∧ p.toSubgraph.verts=univ ∧
        (∀a b,p.toSubgraph.Adj a b↔L.actualNativeUndirectedPrimalGraph.Adj a b) := by
  classical
  obtain ⟨L,lc,read⟩ := R.the_exact_native_vertex_link_has_its_own_realization_in_the_same_labels_and_same_physical_weights v
  have con := R.every_actual_native_angular_vertex_has_a_connected_original_link v
  letI : PreconnectedSpace ↥(R.nativeOriginalLink v) :=
    isPreconnected_iff_preconnectedSpace.mp con.isPreconnected
  letI : Finite K := R.labelsFinite
  letI : Finite L.ActiveVertex := inferInstance
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨x,hx⟩ := con.nonempty
  let z : R.nativeOriginalLink v := ⟨x,hx⟩
  let w := ActualNativeAngularTreeCotree.nativeCutWeight (R:=L) z
  let S := L.nativeActualSimplexAt z
  have data := ActualNativeAngularTreeCotree.nativeCutWeight_data (R:=L) S.property.2
  have some : ∃ j : K,0<w j := by
    by_contra! off
    have hz : ∀ j,w j=0 := fun j=>le_antisymm (off j) (data.1 j)
    have sum : (∑j,w j)=1 := data.2.1
    simp [hz] at sum
  obtain ⟨j,hj⟩ := some
  have jS := L.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 hj
  let start : L.ActiveVertex := ⟨j,L.everyFacePresent S.val S.property.1 _ (singleton_subset_iff.mpr jS)⟩
  let G := L.actualNativeUndirectedPrimalGraph
  have count (i : L.ActiveVertex) : (G.neighborSet i).ncard=2 := by
    obtain ⟨p,q,pq,h⟩ :=
      R.the_actual_native_vertex_link_realization_has_one_graph_with_exactly_two_true_neighbors_at_each_of_its_original_labels D v L lc i
    rw [show G.neighborSet i={p,q} from h,Set.ncard_pair pq]
  have cycles : G.IsCycles := fun _ _=>count _
  have live : (G.neighborSet start).Nonempty := by
    obtain ⟨p,q,pq,h⟩ :=
      R.the_actual_native_vertex_link_realization_has_one_graph_with_exactly_two_true_neighbors_at_each_of_its_original_labels D v L lc start
    exact ⟨p,h.symm ▸ (Or.inl rfl : p∈({p,q}:Set L.ActiveVertex))⟩
  have own : start∈(G.connectedComponentMk start).supp := by
    change G.connectedComponentMk start=G.connectedComponentMk start
    rfl
  obtain ⟨p,cy,cover⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp own live
  have whole : p.toSubgraph.verts=univ := by
    rw [cover]
    ext x
    constructor
    · intro _
      exact mem_univ x
    · intro _
      have r := L.relabel_native_primal_walk_as_actual_graph_reachability
        (L.the_same_physical_connected_angle_has_connected_true_active_vertex_graph x start)
      change G.connectedComponentMk x=G.connectedComponentMk start
      exact Quot.sound r
  refine ⟨L,lc,read,start,p,cy,whole,?_⟩
  intro a b
  have asup : a∈p.support := (p.mem_verts_toSubgraph).1 (whole.symm ▸ mem_univ a)
  have n := cy.ncard_neighborSet_toSubgraph_eq_two asup
  have eq : p.toSubgraph.neighborSet a=G.neighborSet a :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a) ((count a).trans n.symm).le
  change b∈p.toSubgraph.neighborSet a↔b∈G.neighborSet a
  rw [eq]

end ActualOriginalAngularFiniteSimplicialRealization
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_actual_native_vertex_link_realization_has_one_graph_with_exactly_two_true_neighbors_at_each_of_its_original_labels
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_same_original_native_vertex_link_is_one_entire_actual_cycle_with_the_parent_coordinates
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
