import TOD6_HORIZON_ACTUAL_SEPARATED_COUNTABLE_OPEN_ATLAS_R2
import NULL_AREA_NULL_SUBSET_PROJECTED_R3
open Set Function Topology
namespace EMClassification
noncomputable section
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [SecondCountableTopology M]

theorem original_actual_at_most_two_chart_labels_over_ambient_second_countable
    (π : X → M) (D : Set M) (hD : D.Nonempty) (hπ : ∀ x, π x ∈ D)
    (U : D → Set M) (hU : ∀ z, IsOpen (U z)) (hUz : ∀ z : D, z.1 ∈ U z)
    (V : D → Bool → Set X) (hV : ∀ z i, IsOpen (V z i))
    (hC : ∀ z x, π x ∈ U z → ∃ i : Bool, x ∈ V z i)
    (hSC : ∀ z i, SecondCountableTopology ↥(V z i)) :
    SecondCountableTopology X := by
  let _ : Nonempty D := hD.to_subtype
  have hcover : D ⊆ ⋃ z : D, U z :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hUz ⟨x,hx⟩⟩
  have hl : IsLindelof D := isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
  obtain ⟨seq,hseq⟩ := hl.indexed_countable_subcover U hU hcover
  let W := fun j : ℕ × Bool => V (seq j.1) j.2
  apply original_actual_labeled_countable_open_atlas_second_countable W
    (fun i => hV _ i.2) _ (fun i => hSC _ i.2)
  intro x
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hseq (hπ x))
  obtain ⟨i,hi⟩ := hC (seq n) x hn
  exact ⟨(n,i),hi⟩

end
end EMClassification
#print axioms EMClassification.original_actual_at_most_two_chart_labels_over_ambient_second_countable