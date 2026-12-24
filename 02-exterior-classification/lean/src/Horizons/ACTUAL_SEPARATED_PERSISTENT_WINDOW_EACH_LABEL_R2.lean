import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_ENTIRE_COVER
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def OriginalLocalExteriorBranchPair.swap {E : Set X} {p : X}
    (B : OriginalLocalExteriorBranchPair E p) : OriginalLocalExteriorBranchPair E p where
  pos := B.neg
  neg := B.pos
  window := B.window
  window_nhds := B.window_nhds
  pos_open := B.neg_open
  neg_open := B.pos_open
  disjoint_sides := B.disjoint_sides.symm
  pos_in := B.neg_in
  neg_in := B.pos_in
  cover := fun _ hx => (B.cover hx).elim Or.inr Or.inl
  pos_cofinal := B.neg_cofinal
  neg_cofinal := B.pos_cofinal

theorem original_actual_persistent_windows_per_label_for_joint
    (E : Set X) (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (U V W : Set X) (hU : IsOpen U) (hl : l.point ∈ U)
    (h : ∀ q ∈ U, ∃ B : OriginalLocalExteriorBranchPair E q, B.pos = V ∧ B.neg = W) :
    ∃ U' V' W' : Set X, IsOpen U' ∧ IsOpen V' ∧ IsOpen W' ∧ Disjoint V' W' ∧ V' ⊆ E ∧
      E ∩ U' ⊆ V' ∪ W' ∧ l.point ∈ U' ∧ V' ∈ l.germ ∧
      ∀ q ∈ U', ∃ B : OriginalLocalExteriorBranchPair E q, B.pos = V' ∧ B.neg = W' := by
  obtain ⟨B,hBV,hBW⟩ := h l.point hl
  have hVC : IsOpen V := hBV ▸ B.pos_open
  have hWC : IsOpen W := hBW ▸ B.neg_open
  have hD : Disjoint V W := by simpa only [hBV,hBW] using B.disjoint_sides
  have hc : E ∩ U ⊆ V ∪ W := by
    intro q hq
    obtain ⟨C,hCV,hCW⟩ := h q hq.2
    have hh := C.cover ⟨hq.1,mem_of_mem_nhds C.window_nhds⟩
    simpa only [hCV,hCW] using hh
  rcases original_actual_persistent_two_labels_cover_entire_projection_window E U V W h
      (show l ∈ OriginalExteriorSideGerm.point ⁻¹' U from hl) with hV|hW
  · exact ⟨U,V,W,hU,hVC,hWC,hD,hBV ▸ B.pos_in,hc,hl,hV.2,h⟩
  · refine ⟨U,W,V,hU,hWC,hVC,hD.symm,hBW ▸ B.neg_in,(by simpa only [union_comm W V] using hc),
      hl,hW.2,?_⟩
    intro q hq
    obtain ⟨C,hCV,hCW⟩ := h q hq
    exact ⟨C.swap,hCW,hCV⟩

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_windows_per_label_for_joint