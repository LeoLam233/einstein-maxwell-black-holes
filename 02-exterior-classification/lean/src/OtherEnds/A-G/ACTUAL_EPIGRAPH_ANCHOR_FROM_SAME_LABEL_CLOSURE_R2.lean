import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3
import TOD6_OTHER_END_ACTUAL_BUFFERED_CUT_EPIGRAPH_SAME_COMPONENT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The anchor in a genuine strict epigraph is selected from the very
same original component whose lifted closure supplied the boundary
label. No neighboring disconnected sheet can supply the anchor. -/
theorem other_end_actual_epigraph_anchor_from_same_labelled_cut_closure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E V : Set X) (C : Set X) (hCE : C ⊆ E)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (hCL : l ∈ closure {k : OriginalExteriorSideGerm (originalExteriorSideLabels E) | k.point ∈ C})
    (hV : IsOpen V) (hVg : V ∈ l.germ) (A : Set X) (hA : IsOpen A)
    (hlA : l.point ∈ A) (U : Set Y) (a : Y → ℝ) (H : ℝ)
    (F : Y × ℝ → X)
    (hChart : (A ∩ V) ∩ C ⊆ F '' originalWedgeEpigraph a U H) :
    ∃ q ∈ originalWedgeEpigraph a U H, F q ∈ C := by
  let W : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)) :=
    OriginalExteriorSideGerm.sideWindow A V
  have hlW : l ∈ W := ⟨hlA,hVg⟩
  have hWo : IsOpen W := OriginalExteriorSideGerm.isOpen_side_window A V hA hV
  obtain ⟨k,hKW,hKC⟩ := mem_closure_iff_nhds.mp hCL W (hWo.mem_nhds hlW)
  have hPt : k.point ∈ V := by
    have hf := original_exterior_interior_all_label_filters_are_actual_nhds E k (hCE hKC)
    have hK : V ∈ k.germ := hKW.2
    rw [hf] at hK
    exact mem_of_mem_nhds hK
  obtain ⟨q,hq,hF⟩ := hChart ⟨⟨hKW.1,hPt⟩,hKC⟩
  exact ⟨q,hq,hF.symm ▸ hKC⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_epigraph_anchor_from_same_labelled_cut_closure
