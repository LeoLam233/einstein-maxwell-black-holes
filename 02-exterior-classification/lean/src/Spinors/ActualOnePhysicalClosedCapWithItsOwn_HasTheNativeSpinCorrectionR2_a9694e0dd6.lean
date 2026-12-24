import integration_tod3.SpinActualTheGenuineZeroSphereLinkOfEachActualRankedTriangleSelectsItsOwnTwoTetrahedraR2
import integration_tod3.SpinActualTheGenuineSimplyConnectedRankedVertexLinkGluesItsChargesFromStrictlyLargerSupportsR2

/-! In the actual capped body's one finite mesh, a face has its
geometric zero-sphere of cofaces, an edge its realized circle, and a
vertex its simply connected realized spherical link. The original
triangle and tetrahedron boundary rows therefore have exactly the
local signs required on every support. The same closed-cell argument
on the whole simply connected cap proves the native mod-two exactness
that removes the spin defect on the old physical section. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000

variable {J : Type*} [Fintype J] [LinearOrder J]

local instance actualSpinClosedCapRankedNativeCellsAreFinite (K : Set (Finset J)) (n : ℕ) :
    Fintype (ActualSpinRankedNativeCell K n) := Fintype.ofFinite _

theorem actual_spin_the_actual_closed_cap_and_the_true_sphere_links_of_its_own_finite_mesh_pay_the_entire_native_degree_two_cocycle_correction
    {K : Set (Finset J)} [LocallyPathConnectedSpace (actualSpinBarycentricUnderlying K)]
    [SimplyConnectedSpace (actualSpinBarycentricUnderlying K)]
    (base : actualSpinBarycentricUnderlying K)
    (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (pure : ∀ s ∈ K, ∃ t : ActualSpinRankedNativeCell K 4, s ⊆ t.val)
    (edge : ActualSpinRankedNativeCell K 2)
    (zeroSphere : ∀ f : ActualSpinRankedNativeCell K 3,
      Nonempty (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K f.val) ≃ Fin 2))
    (circle : ∀ e : ActualSpinRankedNativeCell K 2,
      PreconnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K e.val)))
    (sphere : ∀ v : ActualSpinRankedNativeCell K 1,
      LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)) ∧
      SimplyConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val))) :
    LinearMap.ker (actualSpinRankedNativeD₂ edge) = LinearMap.range (actualSpinRankedNativeD₃ down) ∧
    ∀ φ : (ActualSpinRankedNativeCell K 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ z, φ (actualSpinRankedNativeD₃ down z)=0) →
      ∃ β : (ActualSpinRankedNativeCell K 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        β.comp (actualSpinRankedNativeD₂ edge)=φ := by
  classical
  let T := ActualSpinRankedNativeCell K 4
  let F := ActualSpinRankedNativeCell K 3
  let E := ActualSpinRankedNativeCell K 2
  let d₃ := actualSpinRankedNativeD₃ down
  let d₂ := actualSpinRankedNativeD₂ edge
  have sides (f : F) : ∃ lo hi : T, lo ≠ hi ∧ ∀ t, f.val ⊆ t.val ↔ t=lo ∨ t=hi :=
    actual_spin_each_native_triangle_with_its_true_zero_sphere_realization_has_exactly_two_incident_original_tetrahedra pure f
      (Classical.choice (zeroSphere f))
  choose lo hi diff own using sides
  have rows := actual_spin_both_ranked_chain_rows_read_genuine_coface_inclusion_and_their_composition_is_zero down edge
  have frow (z : T → ZMod 2) (f : F) : d₃ z f = z (lo f)+z (hi f) := by
    have pieces : (∑ t ∈ ({lo f,hi f}:Finset T), if f.val⊆t.val then z t else 0)=
        ∑ t : T, if f.val⊆t.val then z t else 0 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ outside
      exact if_neg (fun h => outside (by simpa only [Finset.mem_insert,Finset.mem_singleton] using (own f t).mp h))
    rw [rows.2.1,←pieces,Finset.sum_pair (diff f),if_pos ((own f _).mpr (Or.inl rfl)),
      if_pos ((own f _).mpr (Or.inr rfl))]
  have tc (t : T) : t.val.card=3+1 := t.property.2
  have fc (f : F) : f.val.card=3 := f.property.2
  have higher (s : Finset J) (size : 2≤s.card) (live : ∃ u ∈ K, s ⊆ u) :
      (∀ a b : T, s ⊆ a.val → s ⊆ b.val →
        Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi s) a b) ∧
      ∀ z : F → ZMod 2, d₂ z=0 → ∃ q : T → ZMod 2,
        ∀ f, s ⊆ (lo f).val → s ⊆ (hi f).val → q (lo f)+q (hi f)=z f := by
    obtain ⟨u,ku,su⟩ := live
    obtain ⟨t,ht⟩ := pure u ku
    have hmax : s.card≤4 := (Finset.card_le_card (su.trans ht)).trans_eq t.property.2
    have nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
    have ks : s ∈ K := down s u ku su nonempty
    by_cases large : s.card=4
    · have r := actual_spin_the_native_top_and_single_wall_links_supply_both_coface_paths_and_every_prescribed_local_charge
        (fun t : T => t.val) (fun f : F => f.val) lo hi 3 s Subtype.val_injective Subtype.val_injective
        tc fc own diff (Or.inl large)
      exact ⟨r.1,fun z _ => r.2 z⟩
    · by_cases middle : s.card=3
      · let f : F := ⟨s,ks,middle⟩
        have r := actual_spin_the_native_top_and_single_wall_links_supply_both_coface_paths_and_every_prescribed_local_charge
          (fun t : T => t.val) (fun f : F => f.val) lo hi 3 s Subtype.val_injective Subtype.val_injective
          tc fc own diff (Or.inr ⟨f,rfl⟩)
        exact ⟨r.1,fun z _ => r.2 z⟩
      · let e : E := ⟨s,ks,by omega⟩
        let _ : PreconnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K e.val)) := circle e
        have r := actual_spin_the_finite_mesh_uses_the_realized_link_of_its_own_edge_to_integrate_the_exact_original_face_charges
          down pure lo hi own diff e
        refine ⟨r.1,?_⟩
        intro z hz
        have balance : (actualSpinRankedNativeD₂ e z) e = d₂ z e :=
          ((actual_spin_both_ranked_chain_rows_read_genuine_coface_inclusion_and_their_composition_is_zero down e).1 z e).trans (rows.1 z e).symm
        exact r.2 z (balance.trans (congrFun hz e))
  have every (s : Finset J) (sne : s.Nonempty) (live : ∃ u ∈ K, s ⊆ u) :
      (∀ a b : T, s ⊆ a.val → s ⊆ b.val →
        Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi s) a b) ∧
      ∀ z : F → ZMod 2, d₂ z=0 → ∃ q : T → ZMod 2,
        ∀ f, s ⊆ (lo f).val → s ⊆ (hi f).val → q (lo f)+q (hi f)=z f := by
    by_cases high : 2≤s.card
    · exact higher s high live
    · have h₁ := Finset.card_pos.mpr sne
      obtain ⟨u,ku,su⟩ := live
      let v : ActualSpinRankedNativeCell K 1 := ⟨s,down s u ku su sne,by omega⟩
      let _ : LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)) := (sphere v).1
      let _ : SimplyConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)) := (sphere v).2
      have con (r : Finset J) (big : v.val ⊂ r) (rn : ∃ t ∈ K, r ⊆ t) :=
        (higher r (by have h := Finset.card_lt_card big; change s.card<r.card at h; omega) rn).1
      have rr := actual_spin_the_same_genuine_simply_connected_vertex_link_integrates_its_original_charges_from_only_strictly_larger_links
        pure lo hi own diff v con
      refine ⟨rr.1,?_⟩
      intro z hz
      apply rr.2 z
      intro r big rn
      have size : 2≤r.card := by
        have h := Finset.card_lt_card big
        change s.card<r.card at h
        omega
      exact (higher r size rn).2 z hz
  exact actual_spin_the_same_finite_closed_realization_recovers_whole_native_cycle_exactness_from_its_genuine_combinatorial_links
    K base (fun t : T => t.val) (fun f : F => f.val) lo hi
    (fun t => t.property.1) (fun f => f.property.1)
    (fun t => Finset.card_pos.mp (by rw [t.property.2]; decide))
    (fun f => Finset.card_pos.mp (by rw [f.property.2]; decide)) pure
    (fun f => (own f _).mpr (Or.inl rfl)) (fun f => (own f _).mpr (Or.inr rfl))
    d₃ d₂ rows.2.2 frow (fun r a b => (every r a b).1) (fun z hz r a b => (every r a b).2 z hz)

#print axioms actual_spin_the_actual_closed_cap_and_the_true_sphere_links_of_its_own_finite_mesh_pay_the_entire_native_degree_two_cocycle_correction
end
end EMClassification.Tod3.SpinObstruction
