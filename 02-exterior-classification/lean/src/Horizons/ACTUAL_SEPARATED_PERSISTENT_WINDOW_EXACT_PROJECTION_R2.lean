import TOD6_HORIZON_ACTUAL_SEPARATED_WINDOW_PROJECTION_READBACK
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_persistent_branch_label_lifts_closed_window_reads_point
    (E U V W : Set X)
    (he : ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair E p, B.pos = V ∧ B.neg = W) :
    ∃ L : (↥(closure V ∩ U)) ≃ₜ
      (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V :
        Set (OriginalExteriorSideGerm (originalExteriorSideLabels E))), ∀ x, (L.symm x : X) = x.val.point := by
  apply OriginalExteriorSideGerm.side_window_homeomorph_original_closure_reads_point
  · intro p hp
    obtain ⟨B,hV,_⟩ := he p hp.2
    exact ⟨B,Or.inl hV.symm⟩
  · intro l hl
    change l.point ∈ U ∧ V ∈ l.germ at hl
    obtain ⟨B,hV,_hW⟩ := he l.point hl.1
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E l.point B l rfl with h|h
    · simpa only [hV] using h
    · have hM : B.pos ∈ 𝓝[B.neg] l.point := by
        rw [←h.2,hV]
        exact hl.2
      have hempty : ∅ ∈ 𝓝[B.neg] l.point := by
        rw [← Set.disjoint_iff_inter_eq_empty.mp B.disjoint_sides]
        exact inter_mem hM self_mem_nhdsWithin
      have _ : NeBot (𝓝[B.neg] l.point) := mem_closure_iff_nhdsWithin_neBot.mp h.1
      exact (Filter.empty_notMem (𝓝[B.neg] l.point) hempty).elim

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_branch_label_lifts_closed_window_reads_point