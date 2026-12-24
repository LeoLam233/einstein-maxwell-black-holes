import C30RSeatSpin.OriginalPhysicalAFiniteClosedAngularIncidenceWithExactEdgeSignsHasEulerCharacteristicTwoR2

/-! Pick a minimal connected subset of the actual endpoint table.
Removing any of its own wires separates its two physical endpoints.
The corresponding step functions give the individual edge basis and
hence prescribe all true differences on this same spanning tree. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {E V : Type*}

def originalSelectedNativeEdgeStep (a b : E→V) (P : Finset E) (x y : V) : Prop :=
  ∃ e∈P,a e=x ∧ b e=y

abbrev originalSelectedNativeWalk (a b : E→V) (P : Finset E) (x y : V) : Prop :=
  Relation.EqvGen (originalSelectedNativeEdgeStep a b P) x y

private theorem native_path_steps_can_be_replaced_by_actual_subwalks {X : Type*}
    {p q : X→X→Prop} (edge : ∀ {x y}, p x y→Relation.EqvGen q x y)
    {x y : X} (walk : Relation.EqvGen p x y) : Relation.EqvGen q x y := by
  induction walk with
  | rel x y h => exact edge h
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ h => exact Relation.EqvGen.symm x y h
  | trans x y z _ _ h k => exact Relation.EqvGen.trans x y z h k

theorem on_the_real_native_endpoint_table_one_minimal_connected_wire_set_has_every_wire_separating_its_two_own_endpoints
    [Fintype E] [DecidableEq E] (a b : E→V)
    (connected : ∀ x y,Relation.EqvGen (nativeFiniteAngularWalkRelation a b) x y) :
    ∃ P : Finset E,(∀ x y,originalSelectedNativeWalk a b P x y) ∧
      ∀ e∈P,¬originalSelectedNativeWalk a b (P.erase e) (a e) (b e) := by
  classical
  have full (x y : V) : originalSelectedNativeWalk a b Finset.univ x y := by
    apply native_path_steps_can_be_replaced_by_actual_subwalks _ (connected x y)
    rintro u v ⟨e,r,s⟩
    exact Relation.EqvGen.rel _ _ ⟨e,Finset.mem_univ e,r,s⟩
  have existsSize : ∃ n : ℕ,∃ P : Finset E,P.card=n ∧ ∀ x y,originalSelectedNativeWalk a b P x y :=
    ⟨_,Finset.univ,rfl,full⟩
  obtain ⟨P,sz,keep⟩ := Nat.find_spec existsSize
  have minimal (Q : Finset E) (h : ∀ x y,originalSelectedNativeWalk a b Q x y) :
      P.card≤Q.card := sz.symm ▸ Nat.find_min' existsSize ⟨Q,rfl,h⟩
  refine ⟨P,keep,?_⟩
  intro e he route
  have remaining (x y : V) : originalSelectedNativeWalk a b (P.erase e) x y := by
    apply native_path_steps_can_be_replaced_by_actual_subwalks _ (keep x y)
    rintro u v ⟨f,fp,rfl,rfl⟩
    by_cases equal : f=e
    · subst f
      exact route
    · exact Relation.EqvGen.rel _ _ ⟨f,Finset.mem_erase.mpr ⟨equal,fp⟩,rfl,rfl⟩
  exact (not_lt_of_ge (minimal (P.erase e) remaining))
    (Finset.card_lt_card (Finset.erase_ssubset he))

theorem every_native_wire_with_a_separating_cut_has_its_own_independent_signed_edge_difference
    {C : Type*} [Field C] [DecidableEq E] (a b : E→V) (P : Finset E)
    (separates : ∀ e∈P,¬originalSelectedNativeWalk a b (P.erase e) (a e) (b e))
    (s : ↥P→C) : ∃ h : V→C,∀ e : ↥P,h (b e.val)-h (a e.val)=s e := by
  classical
  let cut (e : ↥P) (x : V) : C :=
    if originalSelectedNativeWalk a b (P.erase e.val) (a e.val) x then 0 else 1
  have oneBasis (e f : ↥P) : cut e (b f.val)-cut e (a f.val)=if f=e then 1 else 0 := by
    by_cases same : f=e
    · subst f
      have h1 : originalSelectedNativeWalk a b (P.erase e.val) (a e.val) (a e.val) :=
        Relation.EqvGen.refl _
      have h2 := separates e.val e.property
      simp [cut,h1,h2]
    · have ne : f.val≠e.val := fun q=>same (Subtype.ext q)
      have step : originalSelectedNativeWalk a b (P.erase e.val) (a f.val) (b f.val) :=
        Relation.EqvGen.rel _ _ ⟨f.val,Finset.mem_erase.mpr ⟨ne,f.property⟩,rfl,rfl⟩
      have side : originalSelectedNativeWalk a b (P.erase e.val) (a e.val) (a f.val) ↔
          originalSelectedNativeWalk a b (P.erase e.val) (a e.val) (b f.val) :=
        ⟨fun h=>Relation.EqvGen.trans _ _ _ h step,fun h=>
          Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ step)⟩
      simp [cut,same,side]
  let h (x : V) := ∑ e : ↥P,s e*cut e x
  refine ⟨h,?_⟩
  intro e
  change (∑ j : ↥P,s j*cut j (b e.val))-(∑ j : ↥P,s j*cut j (a e.val))=s e
  rw [← Finset.sum_sub_distrib]
  simp_rw [←mul_sub,oneBasis,mul_ite,mul_one,mul_zero]
  simp

theorem a_finite_connected_native_wire_table_has_a_spanning_tree_whose_each_edge_value_is_an_independent_vertex_difference
    {C : Type*} [Field C] [Fintype E] [DecidableEq E] (a b : E→V)
    (connected : ∀ x y,Relation.EqvGen (nativeFiniteAngularWalkRelation a b) x y) :
    ∃ P : Finset E,
      (∀ x y,originalSelectedNativeWalk a b P x y) ∧
      (∀ e∈P,¬originalSelectedNativeWalk a b (P.erase e) (a e) (b e)) ∧
      (∀ s : ↥P→C,∃ h : V→C,∀ e : ↥P,h (b e.val)-h (a e.val)=s e) := by
  obtain ⟨P,full,cut⟩ :=
    on_the_real_native_endpoint_table_one_minimal_connected_wire_set_has_every_wire_separating_its_two_own_endpoints a b connected
  exact ⟨P,full,cut,every_native_wire_with_a_separating_cut_has_its_own_independent_signed_edge_difference a b P cut⟩

#print axioms a_finite_connected_native_wire_table_has_a_spanning_tree_whose_each_edge_value_is_an_independent_vertex_difference
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
