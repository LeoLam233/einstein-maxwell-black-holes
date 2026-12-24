import TOD6_OTHER_END_ACTUAL_EXACT_ONE_ORIGINAL_QUADRANT_PERSISTS
import TOD6_OTHER_END_ACTUAL_EXACT_TWO_ORIGINAL_QUADRANTS_PERSIST
import TOD6_OTHER_END_ACTUAL_SELECTED_LABEL_EXACT_SIGNED_FUNCTIONS_AND_PREDICATE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- Produce a single persistent physical side for the selected
original corner label. Nearby points of its closed face have actual
labels in the same space, not a surrogate projected branch. -/
theorem ClassificationInput.other_end_actual_selected_corner_has_persistent_original_side
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : l.point ∈ H.HplusClosed) (hM : l.point ∈ H.HminusClosed) :
    let p := l.point
    ∃ D : H.OriginalOneSideCornerJetBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ W A : Set M,
      IsOpen W ∧ p ∈ W ∧ IsOpen A ∧ A ⊆ H.outside ∧ p ∈ closure A ∧ l.germ = 𝓝[A] p ∧
      (∀ q ∈ W, A ∈ originalExteriorSideLabels H.outside q) ∧
      (∀ q ∈ W, q ∈ A ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) := by
  intro p
  have hCl := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  obtain ⟨B,hFut,U,hFU,hPU,hQU,hn,ho|⟨D,hFD,hPD,hQD,he⟩⟩ :=
    H.original_corner_shared_actual_jet_boxes_keep_same_future_column hP hM hCl
  · have hpos : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
        0 < fderiv ℝ (U.bPlus-U.bMinus) x U.axis := by
      filter_upwards [ho,ball_mem_nhds (0:SpaceModel) B.R_pos] with x h hB hg
      rw [hPU,hQU] at hg ⊢
      exact h hB hg
    obtain ⟨W,A,hW,hp,hPair,hRead⟩ := U.other_end_actual_one_original_quadrant_has_persistent_germ hpos
    obtain ⟨C,hCA,hCE⟩ := hPair p hp
    have hA (q : M) (hq : q ∈ W) : A ∈ originalExteriorSideLabels H.outside q := by
      obtain ⟨C,hC,_⟩ := hPair q hq
      exact ⟨C,Or.inl hC.symm⟩
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside p C l rfl with h|h
    · rw [hCA] at h
      exact ⟨U,by rwa [hFU],W,A,hW,hp,hCA ▸ C.pos_open,hCA ▸ C.pos_in,h.1,h.2,hA,hRead⟩
    · rw [hCE,closure_empty] at h
      exact h.1.elim
  · obtain ⟨W,A,J,hW,hp,hPair,hReadA,hReadJ⟩ := U.other_end_actual_two_original_quadrants_have_persistent_germs D
      (hFU.trans hFD.symm) he (hPD.trans hPU.symm) (hQD.trans hQU.symm) hn
    obtain ⟨C,hCA,hCJ⟩ := hPair p hp
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside p C l rfl with h|h
    · rw [hCA] at h
      refine ⟨U,by rwa [hFU],W,A,hW,hp,hCA ▸ C.pos_open,hCA ▸ C.pos_in,h.1,h.2,?_,hReadA⟩
      intro q hq
      obtain ⟨C,hC,_⟩ := hPair q hq
      exact ⟨C,Or.inl hC.symm⟩
    · rw [hCJ] at h
      refine ⟨D,by rwa [hFD],W,J,hW,hp,hCJ ▸ C.neg_open,hCJ ▸ C.neg_in,h.1,h.2,?_,hReadJ⟩
      intro q hq
      obtain ⟨C,_,hC⟩ := hPair q hq
      exact ⟨C,Or.inr hC.symm⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_corner_has_persistent_original_side
