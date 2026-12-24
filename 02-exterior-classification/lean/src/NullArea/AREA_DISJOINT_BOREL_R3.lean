import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Function MeasureTheory
namespace EMClassification

variable {Y : Type*} [MeasurableSpace Y]

/-- Disjoint Borel pieces for countably many regular inverse charts.
The choice is by the least natural index and does not make any
measurable selection of actual geodesic witnesses. -/
theorem rayFlux_disjoint_borel_pieces (A : Set Y) (U : ℕ → Set Y)
    (hA : MeasurableSet A) (hU : ∀ n, MeasurableSet (U n))
    (hcover : A ⊆ ⋃ n, U n) :
    ∃ P : ℕ → Set Y, (∀ n, MeasurableSet (P n)) ∧ (∀ n, P n ⊆ U n) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, P n) = A := by
  classical
  let P := fun n : ℕ => SDiff.sdiff (A ∩ U n) (⋃ i : {k : ℕ // k < n}, U i.val)
  refine ⟨P,fun n => (hA.inter (hU n)).diff (MeasurableSet.iUnion fun i => hU i.val),
    fun n _ hx => hx.1.2,?_,?_⟩
  · intro m n hmn
    apply disjoint_left.2
    intro y hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact hn.2 (mem_iUnion.2 ⟨⟨m,hlt⟩,hm.1.2⟩)
    · exact hm.2 (mem_iUnion.2 ⟨⟨n,hlt⟩,hn.1.2⟩)
  · ext y
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.1 h
      exact hn.1.1
    · intro hy
      have hm : ∃ n, y ∈ U n := mem_iUnion.1 (hcover hy)
      have hmin : y ∈ U (Nat.find hm) := Nat.find_spec hm
      refine mem_iUnion.2 ⟨Nat.find hm,⟨⟨hy,hmin⟩,?_⟩⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.1 h
      exact (Nat.not_le_of_gt i.property) (Nat.find_min' hm hi)

end EMClassification

#print axioms EMClassification.rayFlux_disjoint_borel_pieces
