import TOD4_S1_ACTUAL_SAME_OLD_CUT_NESTED_PHYSICAL_COMPACT_BUFFERS_R4

open Set Filter Function Metric TopologicalSpace
namespace EMClassification.Tod4
noncomputable section

/-- Disjoint limiting physical end bands admit disjoint compact
ambient reservoirs at one common index. Both sequences remain
on the same physical compact carrier. -/
theorem actualS1_antitone_compact_original_bands_are_disjoint_at_one_index
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (F P : ℕ→Set M) (FM : Antitone F) (PM : Antitone P)
    (FC : ∀ n,IsCompact (F n)) (PC : ∀ n,IsCompact (P n))
    (D : Disjoint (⋂ n,F n) (⋂ n,P n)) : ∃ n,Disjoint (F n) (P n) := by
  by_contra! bad
  let U := fun n=>F n∩P n
  have UC (n : ℕ) : IsCompact (U n) := (FC n).inter_right (PC n).isClosed
  have UN (n : ℕ) : (U n).Nonempty := by
    rw [←Set.not_disjoint_iff_nonempty_inter]
    exact bad n
  have UD : Directed (· ⊇ ·) U := fun a b=>⟨max a b,
    fun _ X=>⟨FM (le_max_left _ _) X.1,PM (le_max_left _ _) X.2⟩,
    fun _ X=>⟨FM (le_max_right _ _) X.1,PM (le_max_right _ _) X.2⟩⟩
  obtain ⟨x,X⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U UD UN UC
    (fun n=>(UC n).isClosed)
  exact Set.disjoint_left.mp D (mem_iInter.mpr fun n=>(mem_iInter.mp X n).1)
    (mem_iInter.mpr fun n=>(mem_iInter.mp X n).2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_antitone_compact_original_bands_are_disjoint_at_one_index
