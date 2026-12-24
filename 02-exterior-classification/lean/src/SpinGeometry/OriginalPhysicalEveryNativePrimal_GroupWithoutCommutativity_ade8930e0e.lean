import C30RSeatSpin.OriginalPhysicalAFiniteNativeWireTreeHasItsOwnSeparatingCutsAndArbitrarySignedEdgeDifferences
import Mathlib.Tactic.Group

/-! Along the actual primal wire tree there is no obstruction to
normalizing group-valued transport. The induction changes the gauge
only on one connected side of each retained original wire. It applies
to the true fundamental group, not only to abelian signs. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
noncomputable section
set_option autoImplicit false

variable {E V G : Type*} [DecidableEq E] [Group G]

theorem original_selected_walk_is_monotone_in_its_actual_finite_wire_set
    (a b : E→V) {P Q : Finset E} (inside : P⊆Q) {x y : V}
    (h : originalSelectedNativeWalk a b P x y) :
    originalSelectedNativeWalk a b Q x y := by
  induction h with
  | rel x y r =>
    obtain ⟨e,he,ea,eb⟩ := r
    exact Relation.EqvGen.rel x y ⟨e,inside he,ea,eb⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ h => exact Relation.EqvGen.symm x y h
  | trans x y z _ _ h k => exact Relation.EqvGen.trans x y z h k

theorem every_separating_native_wire_forest_allows_arbitrary_group_transport_as_true_vertex_differences
    (a b : E→V) (mark : E→G) (P : Finset E)
    (bridges : ∀ e∈P,¬originalSelectedNativeWalk a b (P.erase e) (a e) (b e)) :
    ∃ h : V→G,∀ e∈P,(h (a e))⁻¹*h (b e)=mark e := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _=>1,by simp⟩
  | @insert e U eOff ih =>
    have earlier : ∀ j∈U,¬originalSelectedNativeWalk a b (U.erase j) (a j) (b j) := by
      intro j hj route
      have inclu : U.erase j⊆(insert e U).erase j := by
        intro f ff
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ff).1,Finset.mem_insert_of_mem (Finset.mem_erase.mp ff).2⟩
      exact bridges j (Finset.mem_insert_of_mem hj) (original_selected_walk_is_monotone_in_its_actual_finite_wire_set a b inclu route)
    obtain ⟨h,older⟩ := ih earlier
    let side : Set V := {x | originalSelectedNativeWalk a b U (b e) x}
    let hop := h (a e)*mark e*(h (b e))⁻¹
    let new (x : V) := if x∈side then hop*h x else h x
    have atB : b e∈side := Relation.EqvGen.refl (b e)
    have notA : a e∉side := by
      intro yes
      have hsep := bridges e (Finset.mem_insert_self e U)
      rw [Finset.erase_insert eOff] at hsep
      exact hsep (Relation.EqvGen.symm _ _ yes)
    refine ⟨new,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with same|old
    · subst j
      rw [show new (a e)=h (a e) from if_neg notA,show new (b e)=hop*h (b e) from if_pos atB]
      change (h (a e))⁻¹*((h (a e)*mark e*(h (b e))⁻¹)*h (b e))=_
      group
    · have actual : originalSelectedNativeWalk a b U (a j) (b j) :=
        Relation.EqvGen.rel _ _ ⟨j,old,rfl,rfl⟩
      have eqSide : a j∈side↔b j∈side :=
        ⟨fun q=>Relation.EqvGen.trans _ _ _ q actual,fun q=>
          Relation.EqvGen.trans _ _ _ q (Relation.EqvGen.symm _ _ actual)⟩
      by_cases aa : a j∈side
      · have bb := eqSide.1 aa
        rw [show new (a j)=hop*h (a j) from if_pos aa,show new (b j)=hop*h (b j) from if_pos bb]
        calc
          _=(h (a j))⁻¹*h (b j) := by group
          _=_ := older j old
      · have bb : b j∉side := fun h=>aa (eqSide.2 h)
        rw [show new (a j)=h (a j) from if_neg aa,show new (b j)=h (b j) from if_neg bb]
        exact older j old

#print axioms every_separating_native_wire_forest_allows_arbitrary_group_transport_as_true_vertex_differences
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
