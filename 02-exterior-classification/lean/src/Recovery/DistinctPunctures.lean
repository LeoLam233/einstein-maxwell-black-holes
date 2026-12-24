import integration_tod3.RecoveryEndsDeveloping
import Mathlib.Topology.Connected.Basic

/-! C30R L5301–5311. The genuine preimage of a small punctured ball
cannot meet two different tails or both sides of one actual cut.
This is the topological step separating center limits and ruling
out an interior preimage of a center. -/
namespace EMClassification.Tod3.Recovery

open Set

noncomputable section

variable {M X : Type*} [TopologicalSpace M]

theorem connected_avoids_cut_lies_on_one_side {P T C : Set M}
    (Pc : IsPreconnected P) (To : IsOpen T) (Co : IsOpen C)
    (cover : P ⊆ T∪C) (disj : Disjoint T C) (hit : (P∩T).Nonempty) :
    P ⊆ T := by
  intro x xP
  by_contra h
  have xC : x∈C := (cover xP).resolve_left h
  obtain ⟨y,hy⟩ := Pc T C To Co cover hit ⟨x,xP,xC⟩
  exact (Set.disjoint_left.mp disj) hy.2.1 hy.2.2

theorem actual_developing_punctured_preimage_one_tail
    (f : M→X) {U : Set X} {T C : Set M}
    (hU : IsPreconnected (f ⁻¹' U)) (To : IsOpen T) (Co : IsOpen C)
    (cover : f ⁻¹' U ⊆ T∪C) (disj : Disjoint T C)
    (tailImage : (U∩f '' T).Nonempty) :
    f ⁻¹' U ⊆ T := by
  apply connected_avoids_cut_lies_on_one_side hU To Co cover disj
  obtain ⟨y,hy,⟨x,xT,rfl⟩⟩ := tailImage
  exact ⟨x,hy,xT⟩

theorem actual_centers_distinct_via_tail_images {ι : Type*}
    (f : M→X) (y : ι→X) (punctured : X→Set X) (T C : ι→Set M)
    (op : ∀ i,IsOpen (T i)) (oc : ∀ i,IsOpen (C i))
    (disj : ∀ i,Disjoint (T i) (C i))
    (pc : ∀ i,IsPreconnected (f ⁻¹' punctured (y i)))
    (cover : ∀ i,f ⁻¹' punctured (y i) ⊆ T i∪C i)
    (hit : ∀ i,(punctured (y i) ∩ f '' T i).Nonempty)
    (pair : Pairwise fun i j=>Disjoint (T i) (T j)) : Function.Injective y := by
  intro i j same
  by_contra diff
  have one (k : ι) : f ⁻¹' punctured (y k) ⊆ T k :=
    actual_developing_punctured_preimage_one_tail f (pc k) (op k) (oc k) (cover k) (disj k) (hit k)
  obtain ⟨v,hv,⟨x,xT,rfl⟩⟩ := hit i
  have xJ : x∈T j := one j (same ▸ hv)
  exact (Set.disjoint_left.mp (pair diff)) xT xJ

theorem actual_no_interior_center_from_cut
    (f : M→X) {U : Set X} {T C : Set M}
    (hU : IsPreconnected (f ⁻¹' U)) (To : IsOpen T) (Co : IsOpen C)
    (cover : f ⁻¹' U ⊆ T∪C) (disj : Disjoint T C)
    (tailImage : (U∩f '' T).Nonempty) :
    ¬(U∩f '' C).Nonempty := by
  intro h
  obtain ⟨_,hu,⟨x,xC,rfl⟩⟩ := h
  have one := actual_developing_punctured_preimage_one_tail f hU To Co cover disj tailImage
  exact (Set.disjoint_left.mp disj) (one hu) xC

#print axioms connected_avoids_cut_lies_on_one_side
#print axioms actual_developing_punctured_preimage_one_tail
#print axioms actual_centers_distinct_via_tail_images
#print axioms actual_no_interior_center_from_cut

end
end EMClassification.Tod3.Recovery
