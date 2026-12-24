import integration_tod3.SpinActualTopAndCodimensionOneNativeLinksComputeTheirActualCofacesAndAllLocalSideLabels
import integration_tod3.SpinActualTheTrueClosedEdgeLinkIntegratesItsNativeFacesByDegreeTwoAndOneZeroSumWithoutEnumeratingACycle

/-! An ordinary edge has a genuine circle link. Its original incident
tetrahedra are the link's closed edges, and its original incident
triangles are the link's vertices. Connectedness of the actual
realization, plus the exact point support in those closed edges,
gives the dual gallery. The single boundary row at the original
edge, not an independently chosen cyclic list, gives the parity. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9800000

variable {J V E : Type*} [Fintype J] [DecidableEq J] [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

theorem actual_spin_a_genuine_closed_circle_realization_makes_its_actual_dual_graph_connected_with_no_external_gallery
    (K : Set (Finset J)) [PreconnectedSpace (actualSpinBarycentricUnderlying K)]
    (cell : V → Finset J) (vert : E → J) (lo hi : E → V)
    (inj : Injective cell) (vInj : Injective vert)
    (mem : ∀ v, cell v ∈ K) (two : ∀ v, (cell v).card=2)
    (pure : ∀ r ∈ K, ∃ v, r ⊆ cell v)
    (allVerts : ∀ a v, a ∈ cell v → ∃ e, vert e = a)
    (actualEnds : ∀ e v, vert e ∈ cell v ↔ v = lo e ∨ v = hi e)
    (diff : ∀ e, lo e ≠ hi e) :
    ∀ v w, Relation.ReflTransGen (fun v w => ∃ e, (lo e=v ∧ hi e=w) ∨ (hi e=v ∧ lo e=w)) v w := by
  classical
  let C := fun v => actualSpinPhysicalClosedCell K (cell v)
  have shape (v : V) := actual_spin_the_real_closed_cell_is_closed_preconnected_and_contains_its_own_original_barycenter
    K (cell v) (mem v) (by rw [←Finset.card_pos,two]; decide)
  have inSome (x : actualSpinBarycentricUnderlying K) : ∃ v, x ∈ C v := by
    obtain ⟨r,kr,hr⟩ := x.property
    obtain ⟨v,hv⟩ := pure r kr
    let s := actualSpinRealPositiveSupport x.val
    have read (p : Finset J) : s ⊆ p ↔ x.val ∈ actualSpinClosedBarycentricSimplex p :=
      actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K x p
    exact ⟨v,(read (cell v)).mp (((read r).mpr hr).trans hv)⟩
  have cardinal (e : E) : ({vert e}:Finset J).card=1 := Finset.card_singleton _
  have injectiveFace : Injective (fun e : E => ({vert e}:Finset J)) := by
    intro e f h
    exact vInj (Finset.singleton_inj.mp h)
  have incident (x : actualSpinBarycentricUnderlying K) (v w : V) (hv : x ∈ C v) (hw : x ∈ C w) :
      Relation.ReflTransGen (actualSpinIncidentTetStep C lo hi x) v w := by
    let s := actualSpinRealPositiveSupport x.val
    have read (a : V) : s ⊆ cell a ↔ x ∈ C a :=
      actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K x (cell a)
    have v₀ := (read v).mpr hv
    have m₁ : 0<s.card := Finset.card_pos.mpr (actual_spin_original_barycentric_minimum_support_is_nonempty K x)
    have m₂ : s.card ≤ 2 := (Finset.card_le_card v₀).trans_eq (two v)
    have args : s.card=2 ∨ ∃ e : E, ({vert e}:Finset J)=s := by
      by_cases top : s.card=2
      · exact Or.inl top
      · have h : s.card=1 := by omega
        obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
        obtain ⟨e,he⟩ := allVerts a v (v₀ (ha.symm ▸ Finset.mem_singleton_self a))
        exact Or.inr ⟨e,by rw [he,ha]⟩
    have n := (actual_spin_the_native_top_and_single_wall_links_supply_both_coface_paths_and_every_prescribed_local_charge
      cell (fun e => ({vert e}:Finset J)) lo hi 1 s inj injectiveFace two cardinal
      (fun e a => (Finset.singleton_subset_iff.trans (actualEnds e a))) diff args).1 v w v₀ ((read w).mpr hw)
    induction n with
    | refl => exact .refl
    | tail _ h ih => exact (ih ((read _).mp h.1)).tail ⟨(read _).mp h.1,(read _).mp h.2.1,h.2.2⟩
  have out := actual_spin_a_connected_physical_realization_with_connected_incident_links_has_one_global_face_adjacency_component
    C (fun v => (shape v).1) (fun v => ⟨_,(shape v).2.2⟩) inSome lo hi incident
  intro v w
  have p := out v w
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,h | h⟩ := h
    · exact ih.tail ⟨e,Or.inl ⟨h.1.symm,h.2.symm⟩⟩
    · exact ih.tail ⟨e,Or.inr ⟨h.1.symm,h.2.symm⟩⟩

theorem actual_spin_the_actual_realized_edge_link_solves_its_one_native_zero_sum_boundary_row_and_all_its_coface_paths
    (K : Set (Finset J)) [PreconnectedSpace (actualSpinBarycentricUnderlying K)]
    (cell : V → Finset J) (vert : E → J) (lo hi : E → V)
    (inj : Injective cell) (vInj : Injective vert)
    (mem : ∀ v, cell v ∈ K) (two : ∀ v, (cell v).card=2)
    (pure : ∀ r ∈ K, ∃ v, r ⊆ cell v)
    (allVerts : ∀ a v, a ∈ cell v → ∃ e, vert e = a)
    (actualEnds : ∀ e v, vert e ∈ cell v ↔ v = lo e ∨ v = hi e)
    (diff : ∀ e, lo e ≠ hi e) (base : V) :
    (∀ v w, Relation.ReflTransGen (fun v w => ∃ e, (lo e=v ∧ hi e=w) ∨ (hi e=v ∧ lo e=w)) v w) ∧
    ∀ z : E → ZMod 2, (∑ e,z e)=0 → ∃ q : V → ZMod 2, ∀ e, q (lo e)+q (hi e)=z e := by
  have conn := actual_spin_a_genuine_closed_circle_realization_makes_its_actual_dual_graph_connected_with_no_external_gallery
    K cell vert lo hi inj vInj mem two pure allVerts actualEnds diff
  refine ⟨conn,?_⟩
  intro z hsum
  apply actual_spin_the_original_connected_two_incidence_link_integrates_every_true_zero_sum_face_charge_without_selecting_a_cycle_enumeration
    lo hi base diff ?_ conn z hsum
  intro v
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp (two v)
  obtain ⟨u,hu⟩ := allVerts a v (eq.symm ▸ Finset.mem_insert_self a {b})
  obtain ⟨w,hw⟩ := allVerts b v (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨u,w,fun h => ab (hu.symm.trans ((congrArg vert h).trans hw)),?_⟩
  intro e
  change lo e = v ∨ hi e = v ↔ e=u ∨ e=w
  rw [eq_comm (a := lo e),eq_comm (a := hi e),←actualEnds e v,eq]
  simp only [Finset.mem_insert,Finset.mem_singleton,←hu,←hw,vInj.eq_iff]

#print axioms actual_spin_a_genuine_closed_circle_realization_makes_its_actual_dual_graph_connected_with_no_external_gallery
#print axioms actual_spin_the_actual_realized_edge_link_solves_its_one_native_zero_sum_boundary_row_and_all_its_coface_paths
end
end EMClassification.Tod3.SpinObstruction