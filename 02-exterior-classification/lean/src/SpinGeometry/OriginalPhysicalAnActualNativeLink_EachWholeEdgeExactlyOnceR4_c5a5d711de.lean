import C30RSeatSpin.OriginalPhysicalTheSameActualNativeVertexLinkHasExactlyItsOneWholeOriginalCycleGraphR2

/-! Keep the stock genuine cycle walk, but expose its cyclic order on
the actual angular labels and its original unoriented physical edges.
This is the exact order used by the subsequent circular parametrization. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology SimpleGraph Sym2
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable {L : ActualOriginalAngularFiniteSimplicialRealization K X}

def actualNativeCycleNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem an_actual_cycle_cover_has_one_ordered_parametrization_of_its_whole_real_vertex_and_edge_tables
    {a : L.ActiveVertex} (p : L.actualNativeUndirectedPrimalGraph.Walk a a)
    (cy : p.IsCycle) (all : p.toSubgraph.verts=univ)
    (edges : ∀u v,p.toSubgraph.Adj u v↔L.actualNativeUndirectedPrimalGraph.Adj u v) :
    ∃ (V : Fin p.length ≃ L.ActiveVertex) (E : Fin p.length ≃ L.RealUnorientedEdge),
      (∀i,V i=p.getVert i.val) ∧
      ∀ i,(E i).val={(V i).val,(V (actualNativeCycleNext i)).val} := by
  classical
  let n := p.length
  have three : 3≤n := cy.three_le_length
  let v (i : Fin n) := p.getVert i.val
  have vi : Injective v := by
    intro i j eq
    apply Fin.ext
    have hi : i.val∈({k : ℕ | k≤p.length-1}:Set ℕ) := by
      change i.val≤n-1
      omega
    have hj : j.val∈({k : ℕ | k≤p.length-1}:Set ℕ) := by
      change j.val≤n-1
      omega
    exact cy.getVert_injOn' hi hj eq
  have vs : Surjective v := by
    intro u
    have mem : u∈p.support := p.mem_verts_toSubgraph.mp (all.symm ▸ mem_univ u)
    obtain ⟨i,eq,hi⟩ := p.mem_support_iff_exists_getVert.mp mem
    by_cases far : i=p.length
    · refine ⟨⟨0,by omega⟩,?_⟩
      rw [far,p.getVert_length] at eq
      exact p.getVert_zero.trans eq
    · exact ⟨⟨i,by omega⟩,eq⟩
  let V := Equiv.ofBijective v ⟨vi,vs⟩
  have next (i : Fin n) : v (actualNativeCycleNext i)=p.getVert (i.val+1) := by
    change p.getVert ((i.val+1)%n)=p.getVert (i.val+1)
    by_cases h : i.val+1<n
    · rw [Nat.mod_eq_of_lt h]
    · have eq : i.val+1=n := by omega
      rw [eq,Nat.mod_self]
      exact p.getVert_zero.trans p.getVert_length.symm
  have adj (i : Fin n) : L.actualNativeUndirectedPrimalGraph.Adj (v i) (v (actualNativeCycleNext i)) := by
    rw [next]
    exact p.adj_getVert_succ i.isLt
  let e (i : Fin n) : L.RealUnorientedEdge :=
    ⟨{(v i).val,(v (actualNativeCycleNext i)).val},(adj i).2,(v i).val,(v (actualNativeCycleNext i)).val,
      fun h=>(adj i).1 (Subtype.ext h),rfl⟩
  have physicalPair (i j : Fin n) (eq : (e i).val=(e j).val) :
      s(v i,v (actualNativeCycleNext i))=s(v j,v (actualNativeCycleNext j)) := by
    have h : (v i).val∈(e j).val := eq ▸ (show (v i).val∈(e i).val from Or.inl rfl)
    have k : (v (actualNativeCycleNext i)).val∈(e j).val :=
      eq ▸ (show (v (actualNativeCycleNext i)).val∈(e i).val from Or.inr rfl)
    change (v i).val=(v j).val∨(v i).val=(v (actualNativeCycleNext j)).val at h
    change (v (actualNativeCycleNext i)).val=(v j).val∨
      (v (actualNativeCycleNext i)).val=(v (actualNativeCycleNext j)).val at k
    rw [Sym2.eq,Sym2.rel_iff']
    rcases h with h|h <;> rcases k with k|k
    · exact ((adj i).1 (Subtype.ext (h.trans k.symm))).elim
    · exact Or.inl (Prod.ext (Subtype.ext h) (Subtype.ext k))
    · exact Or.inr (Prod.ext (Subtype.ext h) (Subtype.ext k))
    · exact ((adj i).1 (Subtype.ext (h.trans k.symm))).elim
  have ei : Injective e := by
    intro i j eq
    have ih : i.val<p.edges.length := by rw [p.length_edges]; exact i.isLt
    have jh : j.val<p.edges.length := by rw [p.length_edges]; exact j.isLt
    have word : p.edges[i.val]=p.edges[j.val] := by
      rw [p.getElem_edges ih,p.getElem_edges jh,←next i,←next j]
      exact physicalPair i j (congrArg Subtype.val eq)
    let I : Fin p.edges.length := ⟨i.val,ih⟩
    let J : Fin p.edges.length := ⟨j.val,jh⟩
    have word' : (fun i : Fin p.edges.length=>p.edges[i.val]) I=
        (fun i : Fin p.edges.length=>p.edges[i.val]) J := word
    have q := (List.nodup_iff_injective_getElem.mp cy.isTrail.edges_nodup) word'
    exact Fin.ext (congrArg (fun k : Fin p.edges.length=>k.val) q)
  have es : Surjective e := by
    intro d
    obtain ⟨x,y,xy,shape⟩ := d.property.2
    have pair : ({x,y}:Set K)∈L.complex := shape ▸ d.property.1
    let u : L.ActiveVertex := ⟨x,L.everyFacePresent _ pair _ (singleton_subset_iff.mpr (Or.inl rfl))⟩
    let w : L.ActiveVertex := ⟨y,L.everyFacePresent _ pair _ (singleton_subset_iff.mpr (Or.inr rfl))⟩
    have hAdj : (L.actualNativeUndirectedPrimalGraph).Adj u w := ⟨fun h=>xy (congrArg Subtype.val h),pair⟩
    have hh : s(u,w)∈p.toSubgraph.edgeSet := (Subgraph.mem_edgeSet).2 ((edges u w).2 hAdj)
    rw [p.edgeSet_toSubgraph] at hh
    obtain ⟨i,hn,he⟩ := (p.mk_mem_edges_iff_exists).1 hh
    let i₀ : Fin n := ⟨i,hn⟩
    have h : s(v i₀,v (actualNativeCycleNext i₀))=s(u,w) := by rw [next]; exact he
    rw [Sym2.eq,Sym2.rel_iff'] at h
    refine ⟨i₀,Subtype.ext ?_⟩
    change ({(v i₀).val,(v (actualNativeCycleNext i₀)).val}:Set K)=d.val
    rw [shape]
    rcases h with h|h
    · have q : v i₀=u := congrArg Prod.fst h
      have r : v (actualNativeCycleNext i₀)=w := congrArg Prod.snd h
      rw [q,r]
    · have q : v i₀=w := congrArg Prod.fst h
      have r : v (actualNativeCycleNext i₀)=u := congrArg Prod.snd h
      rw [q,r]
      ext z
      change (z = y ∨ z = x) ↔ (z = x ∨ z = y)
      exact or_comm
  exact ⟨V,Equiv.ofBijective e ⟨ei,es⟩,fun _=>rfl,fun _=>rfl⟩

end ActualOriginalAngularFiniteSimplicialRealization
#print axioms ActualOriginalAngularFiniteSimplicialRealization.an_actual_cycle_cover_has_one_ordered_parametrization_of_its_whole_real_vertex_and_edge_tables
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
