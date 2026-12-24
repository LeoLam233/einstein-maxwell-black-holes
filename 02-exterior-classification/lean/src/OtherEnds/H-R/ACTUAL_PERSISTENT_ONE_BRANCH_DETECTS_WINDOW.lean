import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EACH_LABEL_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Only the chosen branch needs to persist across the physical window.
The other branch is allowed to vary with the base point. Membership in
the chosen open side-window still detects exactly the chosen germ. -/
theorem original_actual_persistent_one_branch_detects_same_side_window
    {X : Type*} [TopologicalSpace X] (E U V : Set X)
    (hPers : ∀ p ∈ U, V ∈ originalExteriorSideLabels E p) :
    ∀ l ∈ (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V :
      Set (OriginalExteriorSideGerm (originalExteriorSideLabels E))),
      l.point ∈ closure V ∧ l.germ = 𝓝[V] l.point := by
  intro l hl
  change l.point ∈ U ∧ V ∈ l.germ at hl
  obtain ⟨B,hB⟩ := hPers l.point hl.1
  have hRight (C : OriginalLocalExteriorBranchPair E l.point) (hC : V = C.pos) :
      l.point ∈ closure V ∧ l.germ = 𝓝[V] l.point := by
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E l.point C l rfl with h|h
    · simpa only [hC] using h
    · have hP : C.pos ∈ 𝓝[C.neg] l.point := by
        rw [←h.2,←hC]
        exact hl.2
      have h0 : ∅ ∈ 𝓝[C.neg] l.point := by
        rw [← Set.disjoint_iff_inter_eq_empty.mp C.disjoint_sides]
        exact inter_mem hP self_mem_nhdsWithin
      have _ : NeBot (𝓝[C.neg] l.point) := mem_closure_iff_nhdsWithin_neBot.mp h.1
      exact (Filter.empty_notMem (𝓝[C.neg] l.point) h0).elim
  exact hB.elim (hRight B) (hRight B.swap)

/-- The same one-branch persistence is enough for the physical open
side-window to be homeomorphic to the indicated ambient closed side. -/
theorem original_actual_persistent_one_branch_gives_window_homeomorph
    {X : Type*} [TopologicalSpace X] (E U V : Set X)
    (hPers : ∀ p ∈ U, V ∈ originalExteriorSideLabels E p) :
    Nonempty ((↥(closure V ∩ U)) ≃ₜ
      (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V :
        Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)))) :=
  OriginalExteriorSideGerm.side_window_homeomorph_original_closure U V
    (fun p hp => hPers p hp.2) (original_actual_persistent_one_branch_detects_same_side_window E U V hPers)

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_one_branch_detects_same_side_window
#print axioms EMClassification.original_actual_persistent_one_branch_gives_window_homeomorph
