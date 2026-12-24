import C30RSeatSpin.OriginalPhysicalTheSameActualNativeVertexLinkHasExactlyItsOneWholeOriginalCycleGraphR2

/-! Grow a connected finite subroom inside the same original
separating tree. A new vertex cannot attach to an already connected
subroom through two wires: removing either would then leave a
physical path between its own endpoints. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false
universe u v
variable {V : Type u} {E : Type v}

def actualNativeTreeInternalEdges (a b : E→V) (T : Finset E) (J : Finset V) : Finset E := by
  classical
  exact T.filter (fun e=>a e∈J ∧ b e∈J)

def actualNativeTreeAttachesAlong (a b : E→V) (J : Finset V) (v : V) (e : E) : Prop :=
  (a e=v ∧ b e∈J)∨(b e=v ∧ a e∈J)

def ActualNativeConnectedSubroom (a b : E→V) (T : Finset E) (J : Finset V) : Prop :=
  ∀ x y,x∈J→y∈J → originalSelectedNativeWalk a b (actualNativeTreeInternalEdges a b T J) x y

theorem actual_native_tree_mem_internal {a b : E→V} {T : Finset E} {J : Finset V} {e : E} :
    e∈actualNativeTreeInternalEdges a b T J↔e∈T ∧ a e∈J ∧ b e∈J := by
  classical
  simp [actualNativeTreeInternalEdges]

theorem actual_native_selected_walk_remains_the_same_under_an_inclusion_of_its_physical_wire_sets
    {a b : E→V} {T W : Finset E} (sub : T⊆W) {x y : V}
    (w : originalSelectedNativeWalk a b T x y) :
    originalSelectedNativeWalk a b W x y := by
  induction w with
  | rel x y h =>
    obtain ⟨e,he,p,q⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨e,sub he,p,q⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ h => exact Relation.EqvGen.symm _ _ h
  | trans x y z _ _ h k => exact Relation.EqvGen.trans _ _ _ h k

theorem the_same_native_separating_tree_has_one_unique_edge_from_each_new_attachment_to_its_connected_already_written_room
    [DecidableEq E] (a b : E→V) (T : Finset E) (J : Finset V) (v : V) (out : v∉J)
    (cut : ∀ e∈T,¬originalSelectedNativeWalk a b (T.erase e) (a e) (b e))
    (con : ActualNativeConnectedSubroom a b T J)
    {e f : E} (et : e∈T) (ft : f∈T)
    (ea : actualNativeTreeAttachesAlong a b J v e)
    (fa : actualNativeTreeAttachesAlong a b J v f) :
    f=e := by
  classical
  by_contra ne
  have eout : e∉actualNativeTreeInternalEdges a b T J := by
    intro ei
    obtain ⟨_,aa,bb⟩ := actual_native_tree_mem_internal.1 ei
    exact ea.elim (fun h=>out (h.1 ▸ aa)) (fun h=>out (h.1 ▸ bb))
  have incl : actualNativeTreeInternalEdges a b T J⊆T.erase e := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun same=>eout (same ▸ hi),
      (actual_native_tree_mem_internal.1 hi).1⟩
  have inside (p q : V) (hp : p∈J) (hq : q∈J) :
      originalSelectedNativeWalk a b (T.erase e) p q :=
    actual_native_selected_walk_remains_the_same_under_an_inclusion_of_its_physical_wire_sets incl (con p q hp hq)
  have fstep : originalSelectedNativeWalk a b (T.erase e) (a f) (b f) :=
    Relation.EqvGen.rel _ _ ⟨f,Finset.mem_erase.mpr ⟨ne,ft⟩,rfl,rfl⟩
  apply cut e et
  rcases ea with ⟨e0,ep⟩|⟨e0,ep⟩ <;> rcases fa with ⟨f0,fp⟩|⟨f0,fp⟩
  · rw [e0,←f0]
    exact Relation.EqvGen.trans _ _ _ fstep (inside _ _ fp ep)
  · rw [e0,←f0]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ fstep) (inside _ _ fp ep)
  · rw [e0,←f0]
    exact Relation.EqvGen.trans _ _ _ (inside _ _ ep fp) (Relation.EqvGen.symm _ _ fstep)
  · rw [e0,←f0]
    exact Relation.EqvGen.trans _ _ _ (inside _ _ ep fp) fstep

theorem every_connected_proper_actual_native_tree_room_has_a_new_vertex_with_exactly_one_attachment_and_stays_connected_after_adding_it
    [DecidableEq E] [DecidableEq V]
    (a b : E→V) (T : Finset E) (J : Finset V)
    (whole : ∀x y,originalSelectedNativeWalk a b T x y)
    (cut : ∀ e∈T,¬originalSelectedNativeWalk a b (T.erase e) (a e) (b e))
    (Jnon : J.Nonempty) (Jproper : ∃ x : V,x∉J)
    (con : ActualNativeConnectedSubroom a b T J) :
    ∃ v∉J,∃e∈T,actualNativeTreeAttachesAlong a b J v e ∧
      (∀f∈T,actualNativeTreeAttachesAlong a b J v f→f=e) ∧
      ActualNativeConnectedSubroom a b T (insert v J) := by
  classical
  have cross : ∃ v∉J,∃ e∈T,actualNativeTreeAttachesAlong a b J v e := by
    by_contra no
    have walks (p q : V) (r : originalSelectedNativeWalk a b T p q) : p∈J↔q∈J := by
      induction r with
      | rel x y h =>
        obtain ⟨e,et,rfl,rfl⟩ := h
        constructor
        · intro x
          by_contra y
          exact no ⟨b e,y,e,et,Or.inr ⟨rfl,x⟩⟩
        · intro y
          by_contra x
          exact no ⟨a e,x,e,et,Or.inl ⟨rfl,y⟩⟩
      | refl x => exact Iff.rfl
      | symm x y _ h => exact h.symm
      | trans x y z _ _ h k => exact h.trans k
    obtain ⟨x,hx⟩ := Jnon
    obtain ⟨y,hy⟩ := Jproper
    exact hy ((walks x y (whole x y)).1 hx)
  obtain ⟨v,vo,e,et,ea⟩ := cross
  refine ⟨v,vo,e,et,ea,?_ ,?_⟩
  · intro f ft fa
    exact the_same_native_separating_tree_has_one_unique_edge_from_each_new_attachment_to_its_connected_already_written_room
      a b T J v vo cut con et ft ea fa
  · obtain ⟨u,uj,step⟩ : ∃u∈J,(a e=v ∧ b e=u)∨(b e=v ∧ a e=u) := by
      rcases ea with p|p
      · exact ⟨b e,p.2,Or.inl ⟨p.1,rfl⟩⟩
      · exact ⟨a e,p.2,Or.inr ⟨p.1,rfl⟩⟩
    let W := actualNativeTreeInternalEdges a b T (insert v J)
    have ein : e∈W := by
      apply actual_native_tree_mem_internal.2
      refine ⟨et,?_⟩
      rcases step with ⟨r,q⟩|⟨r,q⟩
      · rw [r,q]; exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem uj⟩
      · rw [r,q]; exact ⟨Finset.mem_insert_of_mem uj,Finset.mem_insert_self _ _⟩
    have vToU : originalSelectedNativeWalk a b W v u := by
      rcases step with ⟨r,q⟩|⟨r,q⟩
      · exact Relation.EqvGen.rel _ _ ⟨e,ein,r,q⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e,ein,q,r⟩)
    have incl : actualNativeTreeInternalEdges a b T J⊆W := by
      intro i ii
      obtain ⟨it,ia,ib⟩ := actual_native_tree_mem_internal.1 ii
      exact actual_native_tree_mem_internal.2 ⟨it,Finset.mem_insert_of_mem ia,Finset.mem_insert_of_mem ib⟩
    have all (x : V) (hx : x∈insert v J) : originalSelectedNativeWalk a b W v x := by
      rcases Finset.mem_insert.mp hx with h|h
      · exact h.symm ▸ Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _ _ _ vToU
          (actual_native_selected_walk_remains_the_same_under_an_inclusion_of_its_physical_wire_sets incl (con u x uj h))
    intro x y hx hy
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (all x hx)) (all y hy)

#print axioms the_same_native_separating_tree_has_one_unique_edge_from_each_new_attachment_to_its_connected_already_written_room
#print axioms every_connected_proper_actual_native_tree_room_has_a_new_vertex_with_exactly_one_attachment_and_stays_connected_after_adding_it
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
