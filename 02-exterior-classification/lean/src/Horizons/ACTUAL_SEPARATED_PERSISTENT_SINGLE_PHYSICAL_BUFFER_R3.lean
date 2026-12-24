import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_ENTIRE_COVER
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_MODEL_CHART_READBACK_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_COMPACT_MODEL_BUFFER_LIFT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y]

theorem original_actual_persistent_single_model_produces_physical_buffer
    (E U A : Set X) (hU : IsOpen U) (p : X) (hpU : p ∈ U)
    (he : ∀ q ∈ U, ∃ B : OriginalLocalExteriorBranchPair E q, B.pos = A ∧ B.neg = ∅)
    (a : OpenPartialHomeomorph X Y) (Q : Set Y) (hQ : IsClosed Q) (hUs : U ⊆ a.source)
    (hRead : ∀ q ∈ U, q ∈ closure A ↔ a q ∈ Q) :
    ∃ U' : Set X, IsOpen U' ∧ p ∈ U' ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' U' ⊆ K := by
  let π := OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E)
  let V := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U A
  obtain ⟨F,hF⟩ := original_actual_persistent_branch_chart_on_closed_model_reads_ambient E U A ∅ hU
    he a Q hUs hRead
  have hpA : p ∈ (a.restrOpen U hU).source := ⟨hUs hpU,hpU⟩
  obtain ⟨W,hW,K,hK,hB⟩ := original_actual_open_label_has_compact_model_buffer
    π V (a.restrOpen U hU) Q hQ F
    (fun x => (hF x).trans (congrFun (OpenPartialHomeomorph.coe_restrOpen a hU) x.val.point).symm) hpA
  obtain ⟨U',hU'W,hU'o,hpU'⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hpU) hW)
  refine ⟨U',hU'o,hpU',K,hK,?_⟩
  intro l hl
  have hlUW := hU'W hl
  have hlV : l ∈ V := by
    rcases original_actual_persistent_two_labels_cover_entire_projection_window E U A ∅ he
        (show l ∈ π ⁻¹' U from hlUW.1) with h | h
    · exact h
    · have := l.germ_neBot
      exact (Filter.empty_notMem l.germ h.2).elim
  exact hB ⟨hlV,hlUW.2⟩

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_single_model_produces_physical_buffer