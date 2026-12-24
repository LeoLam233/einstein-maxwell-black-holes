import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3

open Set Filter Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Every chosen open diagonal condition is imposed only where
its own closed finite marker is active. The resulting original
physical pair room is open and contains the compact diagonal
of interest. Transition conditions can be included as indices
with the intersection of the two closed supports. -/
theorem actualS1_finite_closed_active_log_conditions_have_one_open_physical_pair_room
    {M I : Type*} [TopologicalSpace M] (J : Finset I) (K : Set M)
    (C : I→Set M) (Cc : ∀ i∈J,IsClosed (C i))
    (W : I→Set (M×M)) (Wo : ∀ i∈J,IsOpen (W i))
    (diag : ∀ i∈J,∀ x∈K∩C i,(x,x)∈W i) :
    ∃ U : Set (M×M),IsOpen U∧(∀ x∈K,(x,x)∈U)∧
      ∀ x y,(x,y)∈U→∀ i∈J,x∈C i→(x,y)∈W i := by
  classical
  let P (i : I) : Set (M×M) := Prod.fst ⁻¹' (C i)ᶜ ∪ W i
  have openP (i : I) (I : i∈J) : IsOpen (P i) :=
    (((Cc i I).isOpen_compl).preimage continuous_fst).union (Wo i I)
  have finite (F : Finset I) (H : F⊆J) :
      IsOpen {z : M×M | ∀ i∈F,z∈P i} := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F nF IH =>
      have A : i∈J := H (Finset.mem_insert_self _ _)
      have B : F⊆J := fun j J'=>H (Finset.mem_insert_of_mem J')
      have E : {z : M×M | ∀ k∈insert i F,z∈P k}
        =P i∩{z : M×M | ∀ k∈F,z∈P k} := by
        ext z
        simp only [Set.mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      rw [E]
      exact (openP i A).inter (IH B)
  let U := {z : M×M | ∀ i∈J,z∈P i}
  refine ⟨U,finite J Subset.rfl,?_,?_⟩
  · intro x X i K'
    by_cases H : x∈C i
    · exact Or.inr (diag i K' x ⟨X,H⟩)
    · exact Or.inl H
  · intro x y X i K' XI
    exact (X i K').resolve_left (fun n=>n XI)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_closed_active_log_conditions_have_one_open_physical_pair_room
