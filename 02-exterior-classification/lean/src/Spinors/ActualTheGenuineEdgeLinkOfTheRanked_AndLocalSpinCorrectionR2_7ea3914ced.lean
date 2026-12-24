import integration_tod3.SpinActualTheSameRealizedCircleLinkIntegratesItsOwnOriginalEdgeBoundaryRowWithoutAGalleryAssumption
import integration_tod3.SpinActualBothRankedPhysicalIncidenceOperatorsReadEveryOriginalCofaceAndCancelBoundarySquaredR2

/-! Subtract the original marked edge from the very same incident
triangles and tetrahedra. Their respective closed link cells are
one-vertex and two-vertex cells. The zero-sum in the actual circle
link is precisely that edge's physical boundary row. This proves
both local requirements of the closed-cell descent without ordering
the surrounding tetrahedra or using an extra edge-angle chart. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

variable {J : Type*} [Fintype J] [LinearOrder J]

def actualSpinSameFiniteGeometricLink (K : Set (Finset J)) (s : Finset J) : Set (Finset J) :=
  {r | Disjoint r s ∧ r ∪ s ∈ K}

theorem actual_spin_cofaces_of_the_same_native_face_are_read_by_inclusion_of_their_exact_geometric_link_vertices
    {s a b : Finset J} (hs : s ⊆ b) : a \ s ⊆ b \ s ↔ a ⊆ b := by
  constructor
  · intro h x hx
    by_cases xₛ : x ∈ s
    · exact hs xₛ
    · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hx,xₛ⟩))).1
  · intro h x hx
    obtain ⟨ha,hs⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨h ha,hs⟩

theorem actual_spin_the_finite_mesh_uses_the_realized_link_of_its_own_edge_to_integrate_the_exact_original_face_charges
    {K : Set (Finset J)} (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (pure : ∀ s ∈ K, ∃ t : ActualSpinRankedNativeCell K 4, s ⊆ t.val)
    (lo hi : ActualSpinRankedNativeCell K 3 → ActualSpinRankedNativeCell K 4)
    (own : ∀ f t, f.val ⊆ t.val ↔ t=lo f ∨ t=hi f) (distinct : ∀ f, lo f ≠ hi f)
    (s : ActualSpinRankedNativeCell K 2)
    [PreconnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K s.val))] :
    (∀ a b, s.val ⊆ a.val → s.val ⊆ b.val →
      Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi s.val) a b) ∧
    ∀ z : ActualSpinRankedNativeCell K 3 → ZMod 2, (actualSpinRankedNativeD₂ s z) s = 0 →
      ∃ q : ActualSpinRankedNativeCell K 4 → ZMod 2,
        ∀ f, s.val ⊆ (lo f).val → s.val ⊆ (hi f).val → q (lo f)+q (hi f)=z f := by
  classical
  let V := {t : ActualSpinRankedNativeCell K 4 // s.val ⊆ t.val}
  let E := {f : ActualSpinRankedNativeCell K 3 // s.val ⊆ f.val}
  let _ : Fintype (ActualSpinRankedNativeCell K 3) := Fintype.ofFinite _
  let cell : V → Finset J := fun v => v.val.val \ s.val
  have one (e : E) : (e.val.val \ s.val).card=1 := by
    rw [Finset.card_sdiff_of_subset e.property,e.val.property.2,s.property.2]
  let vert : E → J := fun e => (Finset.card_eq_one.mp (one e)).choose
  have vertRead (e : E) : e.val.val \ s.val = {vert e} := (Finset.card_eq_one.mp (one e)).choose_spec
  let lo₁ : E → V := fun e => ⟨lo e.val,e.property.trans ((own e.val _).mpr (Or.inl rfl))⟩
  let hi₁ : E → V := fun e => ⟨hi e.val,e.property.trans ((own e.val _).mpr (Or.inr rfl))⟩
  have ci : Injective cell := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact (Finset.sdiff_union_of_subset a.property).symm.trans
      ((congrArg (fun r => r ∪ s.val) h).trans (Finset.sdiff_union_of_subset b.property))
  have vi : Injective vert := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have eq : a.val.val \ s.val = b.val.val \ s.val := by rw [vertRead a,vertRead b,h]
    exact (Finset.sdiff_union_of_subset a.property).symm.trans
      ((congrArg (fun r => r ∪ s.val) eq).trans (Finset.sdiff_union_of_subset b.property))
  have mem (v : V) : cell v ∈ actualSpinSameFiniteGeometricLink K s.val := by
    refine ⟨Finset.disjoint_left.mpr (fun _ hh => (Finset.mem_sdiff.mp hh).2),?_⟩
    change (v.val.val \ s.val) ∪ s.val ∈ K
    rw [Finset.sdiff_union_of_subset v.property]
    exact v.val.property.1
  have two (v : V) : (cell v).card=2 := by
    change (v.val.val \ s.val).card=2
    rw [Finset.card_sdiff_of_subset v.property,v.val.property.2,s.property.2]
  have cup (r : Finset J) (kr : r ∈ actualSpinSameFiniteGeometricLink K s.val) : ∃ v : V, r ⊆ cell v := by
    obtain ⟨t,hsub⟩ := pure (r∪s.val) kr.2
    let v : V := ⟨t,fun _ hx => hsub (Finset.mem_union.mpr (Or.inr hx))⟩
    refine ⟨v,?_⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union.mpr (Or.inl hx)),(Finset.disjoint_left.mp kr.1) hx⟩
  have allVert (a : J) (v : V) (ha : a∈cell v) : ∃ e : E, vert e=a := by
    obtain ⟨av,as₀⟩ := Finset.mem_sdiff.mp ha
    let f : Finset J := insert a s.val
    have ft : f ⊆ v.val.val := Finset.insert_subset_iff.mpr ⟨av,v.property⟩
    have fc : f.card=3 := by simp only [f,Finset.card_insert_of_notMem as₀,s.property.2]
    let e : E := ⟨⟨f,down _ _ v.val.property.1 ft (Finset.insert_nonempty ..),fc⟩,fun _ h => Finset.mem_insert_of_mem h⟩
    have only : f \ s.val={a} := by
      ext x
      constructor
      · intro hx
        obtain ⟨xf,xs⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp xf with eq | u
        · exact Finset.mem_singleton.mpr eq
        · exact (xs u).elim
      · intro h
        have same:=Finset.mem_singleton.mp h
        subst x
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self a s.val,as₀⟩
    exact ⟨e,Finset.singleton_inj.mp ((vertRead e).symm.trans only)⟩
  have ends (e : E) (v : V) : vert e ∈ cell v ↔ v=lo₁ e ∨ v=hi₁ e := by
    have r : vert e∈cell v ↔ e.val.val ⊆ v.val.val := by
      rw [← Finset.singleton_subset_iff,←vertRead e]
      exact actual_spin_cofaces_of_the_same_native_face_are_read_by_inclusion_of_their_exact_geometric_link_vertices v.property
    refine r.trans ((own e.val v.val).trans ?_)
    constructor
    · rintro (l | r)
      · exact Or.inl (Subtype.ext l)
      · exact Or.inr (Subtype.ext r)
    · rintro (l | r)
      · exact Or.inl (congrArg Subtype.val l)
      · exact Or.inr (congrArg Subtype.val r)
  have diff (e : E) : lo₁ e ≠ hi₁ e := fun h => distinct e.val (congrArg Subtype.val h)
  obtain ⟨t,ht⟩ := pure s.val s.property.1
  obtain ⟨conn,price⟩ := actual_spin_the_actual_realized_edge_link_solves_its_one_native_zero_sum_boundary_row_and_all_its_coface_paths
    (actualSpinSameFiniteGeometricLink K s.val) cell vert lo₁ hi₁ ci vi mem two cup allVert ends diff ⟨t,ht⟩
  refine ⟨?_,?_⟩
  · intro a b sa sb
    have push (l r:V)
        (p:Relation.ReflTransGen (fun v w:V=>∃e:E,(lo₁ e=v ∧ hi₁ e=w) ∨ (hi₁ e=v ∧ lo₁ e=w)) l r):
        Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi s.val) l.val r.val := by
      induction p with
      | refl => exact .refl
      | @tail v w _ edge ih =>
        obtain ⟨f,h | h⟩ := edge
        · exact ih.tail ⟨v.property,w.property,f.val,Or.inl ⟨(congrArg Subtype.val h.1).symm,(congrArg Subtype.val h.2).symm⟩⟩
        · exact ih.tail ⟨v.property,w.property,f.val,Or.inr ⟨(congrArg Subtype.val h.1).symm,(congrArg Subtype.val h.2).symm⟩⟩
    exact push _ _ (conn ⟨a,sa⟩ ⟨b,sb⟩)
  · intro z hz
    have row := (actual_spin_both_ranked_chain_rows_read_genuine_coface_inclusion_and_their_composition_is_zero down s).1 z s
    have all : (∑ e : E,z e.val)=0 := by
      rw [hz] at row
      change (∑ e : {f : ActualSpinRankedNativeCell K 3 // s.val⊆f.val},z e.val)=0
      rw [←Finset.sum_filter] at row
      rw [Finset.sum_subtype _ (p:=fun f:ActualSpinRankedNativeCell K 3=>s.val⊆f.val) (fun f=>by simp) z] at row
      exact row.symm
    obtain ⟨q,qok⟩ := price (fun e : E => z e.val) all
    let whole (t : ActualSpinRankedNativeCell K 4) := if h : s.val ⊆ t.val then q ⟨t,h⟩ else 0
    refine ⟨whole,?_⟩
    intro f a b
    have meet : (lo f).val ∩ (hi f).val = f.val :=
      actual_spin_distinct_top_cells_sharing_one_codimension_one_face_have_exactly_its_original_vertex_set_as_intersection 3
        _ _ _ (lo f).property.2 (hi f).property.2 f.property.2
        ((own f _).mpr (Or.inl rfl)) ((own f _).mpr (Or.inr rfl)) (fun h => distinct f (Subtype.ext h))
    have hf : s.val ⊆ f.val := by rw [←meet]; exact fun _ h => Finset.mem_inter.mpr ⟨a h,b h⟩
    have r := qok ⟨f,hf⟩
    change q ⟨lo f,_⟩+q ⟨hi f,_⟩=z f at r
    simpa only [whole,dite_eq_left a,dite_eq_left b] using r

#print axioms actual_spin_cofaces_of_the_same_native_face_are_read_by_inclusion_of_their_exact_geometric_link_vertices
#print axioms actual_spin_the_finite_mesh_uses_the_realized_link_of_its_own_edge_to_integrate_the_exact_original_face_charges
end
end EMClassification.Tod3.SpinObstruction