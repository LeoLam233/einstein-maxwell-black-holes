import integration_tod3.SpinActualTheGenuineEdgeLinkOfTheRankedPhysicalMeshPaysItsCofacePathsAndLocalSpinCorrectionR2

/-! A genuine vertex link is a simply connected closed sphere. A
point on it has nonempty positive support, disjoint from the fixed
original vertex. Adjoining that support strictly increases the fixed
face. Consequently edge, face and top-cell results pay every local
side label needed on this smaller sphere. The true closed-cell
descent on the sphere then determines a single label on each of the
incident original tetrahedra; no enumeration of spherical galleries
or assumption about global dual cycles is introduced. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem actual_spin_the_same_genuine_simply_connected_vertex_link_integrates_its_original_charges_from_only_strictly_larger_links
    {K : Set (Finset J)} (pure : ∀ s ∈ K, ∃ t : ActualSpinRankedNativeCell K 4, s ⊆ t.val)
    (lo hi : ActualSpinRankedNativeCell K 3 → ActualSpinRankedNativeCell K 4)
    (own : ∀ f t, f.val ⊆ t.val ↔ t=lo f ∨ t=hi f) (distinct : ∀ f, lo f ≠ hi f)
    (s : ActualSpinRankedNativeCell K 1)
    [LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K s.val))]
    [SimplyConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K s.val))]
    (largerConn : ∀ r : Finset J, s.val ⊂ r → (∃ u ∈ K, r ⊆ u) →
      ∀ a b, r ⊆ a.val → r ⊆ b.val →
      Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi r) a b) :
    (∀ a b, s.val ⊆ a.val → s.val ⊆ b.val →
      Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi s.val) a b) ∧
    ∀ z : ActualSpinRankedNativeCell K 3 → ZMod 2,
      (∀ r : Finset J, s.val ⊂ r → (∃ u ∈ K, r ⊆ u) → ∃ q : ActualSpinRankedNativeCell K 4 → ZMod 2,
        ∀ f, r ⊆ (lo f).val → r ⊆ (hi f).val → q (lo f)+q (hi f)=z f) →
      ∃ q : ActualSpinRankedNativeCell K 4 → ZMod 2,
        ∀ f, s.val ⊆ (lo f).val → s.val ⊆ (hi f).val → q (lo f)+q (hi f)=z f := by
  classical
  let G := actualSpinSameFiniteGeometricLink K s.val
  let B := actualSpinBarycentricUnderlying G
  let V := {t : ActualSpinRankedNativeCell K 4 // s.val ⊆ t.val}
  let E := {f : ActualSpinRankedNativeCell K 3 // s.val ⊆ f.val}
  let cell : V → Finset J := fun t => t.val.val \ s.val
  let edge : E → Finset J := fun f => f.val.val \ s.val
  let lo₁ : E → V := fun f => ⟨lo f.val,f.property.trans ((own f.val _).mpr (Or.inl rfl))⟩
  let hi₁ : E → V := fun f => ⟨hi f.val,f.property.trans ((own f.val _).mpr (Or.inr rfl))⟩
  let C := fun t => actualSpinPhysicalClosedCell G (cell t)
  let U := actualSpinSmallPhysicalStarAt G
  have cut (a : Finset J) (ka : a ∈ K) (sa : s.val ⊆ a) : a \ s.val ∈ G := by
    refine ⟨Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2),?_⟩
    rwa [Finset.sdiff_union_of_subset sa]
  have cellNonempty (t : V) : (cell t).Nonempty := by
    apply Finset.card_pos.mp
    change 0<(t.val.val \ s.val).card
    rw [Finset.card_sdiff_of_subset t.property,t.val.property.2,s.property.2]
    decide
  have edgeNonempty (f : E) : (edge f).Nonempty := by
    apply Finset.card_pos.mp
    change 0<(f.val.val \ s.val).card
    rw [Finset.card_sdiff_of_subset f.property,f.val.property.2,s.property.2]
    decide
  let p := fun t : V => actualSpinNativeClosedCellBarycenter G (cell t) (cellNonempty t)
    (cut t.val.val t.val.property.1 t.property)
  let f := fun i : E => actualSpinNativeClosedCellBarycenter G (edge i) (edgeNonempty i)
    (cut i.val.val i.val.property.1 i.property)
  have geo (t : V) := actual_spin_the_real_closed_cell_is_closed_preconnected_and_contains_its_own_original_barycenter
    G (cell t) (cut _ t.val.property.1 t.property) (cellNonempty t)
  have join (f₀ : ActualSpinRankedNativeCell K 3) : (lo f₀).val ∩ (hi f₀).val = f₀.val :=
    actual_spin_distinct_top_cells_sharing_one_codimension_one_face_have_exactly_its_original_vertex_set_as_intersection 3
      _ _ _ (lo f₀).property.2 (hi f₀).property.2 f₀.property.2
      ((own f₀ _).mpr (Or.inl rfl)) ((own f₀ _).mpr (Or.inr rfl)) (fun h => distinct f₀ (Subtype.ext h))
  have attached (r : Finset J) (f₀ : ActualSpinRankedNativeCell K 3) (a : r ⊆ (lo f₀).val) (b : r ⊆ (hi f₀).val) : r ⊆ f₀.val := by
    rw [←join f₀]
    exact fun x h => Finset.mem_inter.mpr ⟨a h,b h⟩
  let σ := fun (x : B) => actualSpinRealPositiveSupport x.val
  let R := fun (x : B) => σ x ∪ s.val
  have source (x : B) : ∃ u ∈ G, σ x ⊆ u := by
    obtain ⟨u,ku,hu⟩ := x.property
    exact ⟨u,ku,(actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface G x u).mpr hu⟩
  have grows (x : B) : s.val ⊂ R x ∧ ∃ u ∈ K, R x ⊆ u := by
    obtain ⟨u,ku,hu⟩ := source x
    have ru : R x ⊆ u ∪ s.val := by
      intro j hj
      rcases Finset.mem_union.mp hj with a | b
      · exact Finset.mem_union.mpr (Or.inl (hu a))
      · exact Finset.mem_union.mpr (Or.inr b)
    refine ⟨?_,_,ku.2,ru⟩
    have sub : s.val ⊆ R x := fun j hj => Finset.mem_union.mpr (Or.inr hj)
    apply lt_of_le_of_ne sub
    intro eq
    obtain ⟨j,hj⟩ := actual_spin_original_barycentric_minimum_support_is_nonempty G x
    have js : j ∈ s.val := eq.symm ▸ Finset.mem_union.mpr (Or.inl hj)
    exact Finset.disjoint_left.mp ku.1 (hu hj) js
  have read (x : B) (t : V) : R x ⊆ t.val.val ↔ x ∈ C t := by
    obtain ⟨u,ku,hu⟩ := source x
    have old : σ x ⊆ cell t ↔ x ∈ C t :=
      actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface G x (cell t)
    rw [←old]
    constructor
    · intro h j hj
      exact Finset.mem_sdiff.mpr ⟨h (Finset.mem_union.mpr (Or.inl hj)),Finset.disjoint_left.mp ku.1 (hu hj)⟩
    · intro h j hj
      rcases Finset.mem_union.mp hj with h₁ | h₂
      · exact (Finset.mem_sdiff.mp (h h₁)).1
      · exact t.property h₂
  have cover (x : B) : ∃ t : V, x ∈ C t := by
    obtain ⟨u,ku,hu⟩ := (grows x).2
    obtain ⟨t,ht⟩ := pure u ku
    have all := hu.trans ht
    exact ⟨⟨t,fun j hj => all (Finset.mem_union.mpr (Or.inr hj))⟩,(read x _).mp all⟩
  have corners (i : E) : f i ∈ C (lo₁ i) ∩ C (hi₁ i) := by
    have ownI := (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it (edge i) (edgeNonempty i)).1
    have lift (t : V) (r : i.val.val ⊆ t.val.val) : f i ∈ C t := by
      have sub : edge i ⊆ cell t :=
        (actual_spin_cofaces_of_the_same_native_face_are_read_by_inclusion_of_their_exact_geometric_link_vertices t.property).mpr r
      exact ⟨ownI.1,ownI.2.1,fun j hj => ownI.2.2 j (fun h => hj (sub h))⟩
    exact ⟨lift (lo₁ i) ((own i.val _).mpr (Or.inl rfl)),lift (hi₁ i) ((own i.val _).mpr (Or.inr rfl))⟩
  have onLink (x : B) (a b : V) (ha : x ∈ C a) (hb : x ∈ C b) :
      Relation.ReflTransGen (actualSpinIncidentTetStep C lo₁ hi₁ x) a b := by
    let r := R x
    have lift (u v : ActualSpinRankedNativeCell K 4)
        (w : Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi r) u v) :
        ∀ (hu : r ⊆ u.val) (hv : r ⊆ v.val),
          Relation.ReflTransGen (actualSpinIncidentTetStep C lo₁ hi₁ x)
            (⟨u,fun _ h => hu (Finset.mem_union.mpr (Or.inr h))⟩ : V)
            (⟨v,fun _ h => hv (Finset.mem_union.mpr (Or.inr h))⟩ : V) := by
      induction w with
      | refl => intro _ _; exact .refl
      | @tail v w _ step ih =>
        intro h₀ h₂
        have h₁ : r ⊆ v.val := step.1
        refine (ih h₀ h₁).tail ⟨(read x _).mp h₁,(read x _).mp h₂,?_⟩
        obtain ⟨g,p | p⟩ := step.2.2
        · have h : s.val ⊆ g.val := by
            have h₃ : r ⊆ (lo g).val := p.1 ▸ h₁
            have h₄ : r ⊆ (hi g).val := p.2 ▸ h₂
            exact fun _ k => attached r g h₃ h₄ (Finset.mem_union.mpr (Or.inr k))
          exact ⟨⟨g,h⟩,Or.inl ⟨Subtype.ext p.1,Subtype.ext p.2⟩⟩
        · have h : s.val ⊆ g.val := by
            have h₃ : r ⊆ (lo g).val := p.2 ▸ h₂
            have h₄ : r ⊆ (hi g).val := p.1 ▸ h₁
            exact fun _ k => attached r g h₃ h₄ (Finset.mem_union.mpr (Or.inr k))
          exact ⟨⟨g,h⟩,Or.inr ⟨Subtype.ext p.1,Subtype.ext p.2⟩⟩
    exact lift a.val b.val (largerConn r (grows x).1 (grows x).2 a.val b.val ((read x a).mpr ha) ((read x b).mpr hb))
      ((read x a).mpr ha) ((read x b).mpr hb)
  refine ⟨?_,?_⟩
  · intro a b sa sb
    have all := actual_spin_a_connected_physical_realization_with_connected_incident_links_has_one_global_face_adjacency_component
      C (fun t => (geo t).1) (fun t => ⟨p t,(geo t).2.2⟩) cover lo₁ hi₁ onLink (⟨a,sa⟩ : V) ⟨b,sb⟩
    have push (l r:V) (p:Relation.ReflTransGen (fun v w:V=>∃e:E,(v=lo₁ e ∧ w=hi₁ e) ∨ (v=hi₁ e ∧ w=lo₁ e)) l r):
        Relation.ReflTransGen (actualSpinCombinatorialCofaceStep Subtype.val lo hi s.val) l.val r.val := by
      induction p with
      | refl => exact .refl
      | @tail v w _ h ih =>
        obtain ⟨e,h | h⟩ := h
        · exact ih.tail ⟨v.property,w.property,e.val,Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩
        · exact ih.tail ⟨v.property,w.property,e.val,Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩
    exact push _ _ all
  · intro z up
    choose q₀ qrow using fun x : B => up (R x) (grows x).1 (grows x).2
    have star (x : B) := actual_spin_the_small_native_star_at_one_barycentric_point_has_exactly_its_own_closed_coface_incidence G x
    let q₁ : B → V → ZMod 2 := fun x t => q₀ x t.val
    have flip (i : B) (f₀ : E) (x : B) (hx : x ∈ U i) (ha : x ∈ C (lo₁ f₀)) (hb : x ∈ C (hi₁ f₀)) :
        q₁ i (lo₁ f₀)+q₁ i (hi₁ f₀)=z f₀.val := by
      have ok : i ∈ C (lo₁ f₀) ∧ i ∈ C (hi₁ f₀) :=
        ((star i).2.2 (cell (lo₁ f₀)) (cell (hi₁ f₀))).mp ⟨x,hx,ha,hb⟩
      exact qrow i f₀.val ((read i _).mpr ok.1) ((read i _).mpr ok.2)
    obtain ⟨q,qok⟩ := actual_spin_compatible_local_side_labels_on_real_closed_connected_cells_descend_to_one_label_per_cell
      (Classical.choice (inferInstance : Nonempty B))
      C (fun t => (geo t).1) cover (fun t => (geo t).2.1) lo₁ hi₁ onLink
      p (fun t => (geo t).2.2) f corners U (fun i => (star i).2.1) (fun i => (star i).1) (fun i => z i.val) q₁ flip
    let global (t : ActualSpinRankedNativeCell K 4) := if h : s.val ⊆ t.val then q ⟨t,h⟩ else 0
    refine ⟨global,?_⟩
    intro f₀ a b
    have r := qok ⟨f₀,attached s.val f₀ a b⟩
    change q ⟨lo f₀,_⟩+q ⟨hi f₀,_⟩=z f₀ at r
    simpa only [global,dite_eq_left a,dite_eq_left b] using r

#print axioms actual_spin_the_same_genuine_simply_connected_vertex_link_integrates_its_original_charges_from_only_strictly_larger_links
end
end EMClassification.Tod3.SpinObstruction