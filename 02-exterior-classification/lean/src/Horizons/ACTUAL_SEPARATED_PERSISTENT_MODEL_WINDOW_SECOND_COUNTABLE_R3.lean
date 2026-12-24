import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EACH_LABEL_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER
import TOD6_HORIZON_ACTUAL_SEPARATED_COUNTABLE_AMBIENT_TWO_LABELS_R3
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- One actual ambient neighbourhood, with two persistent labels (the
second may be empty). No uniform radius or uniform number of ends is imposed. -/
structure OriginalPersistentExteriorModelWindow (E : Set X) (p : X) where
  U : Set X
  V : Set X
  W : Set X
  openU : IsOpen U
  center : p ∈ U
  pairing : ∀ q ∈ U, ∃ B : OriginalLocalExteriorBranchPair E q, B.pos = V ∧ B.neg = W
  secondV : SecondCountableTopology ↥(OriginalExteriorSideGerm.sideWindow
    (sheets:=originalExteriorSideLabels E) U V)
  secondW : SecondCountableTopology ↥(OriginalExteriorSideGerm.sideWindow
    (sheets:=originalExteriorSideLabels E) U W)

theorem original_actual_model_windows_global_second_countable [SecondCountableTopology X]
    (E : Set X) (hw : ∀ p ∈ closure E, Nonempty (OriginalPersistentExteriorModelWindow E p)) :
    SecondCountableTopology (OriginalExteriorSideGerm (originalExteriorSideLabels E)) := by
  classical
  let π := OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E)
  by_cases hD : (closure E).Nonempty
  · let f : (q : (closure E : Set X)) → OriginalPersistentExteriorModelWindow E q.val :=
      fun q => Classical.choice (hw q.val q.property)
    let V (q : (closure E : Set X)) (i : Bool) :=
      OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) (f q).U
        (if i then (f q).W else (f q).V)
    refine original_actual_at_most_two_chart_labels_over_ambient_second_countable π (closure E) hD
      (original_actual_side_germ_base_point_in_exterior_closure E) (fun q => (f q).U)
      (fun q => (f q).openU) (fun q => (f q).center) V ?_ ?_ ?_
    · intro q i
      obtain ⟨B,hBV,hBW⟩ := (f q).pairing q.val (f q).center
      apply OriginalExteriorSideGerm.isOpen_side_window _ _ (f q).openU
      cases i
      · simpa [hBV] using B.pos_open
      · simpa [hBW] using B.neg_open
    · intro q l hl
      rcases original_actual_persistent_two_labels_cover_entire_projection_window E (f q).U
          (f q).V (f q).W (f q).pairing hl with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · intro q i
      cases i
      · exact (f q).secondV
      · exact (f q).secondW
  · let _ : IsEmpty (OriginalExteriorSideGerm (originalExteriorSideLabels E)) :=
      ⟨fun l => hD ⟨π l,original_actual_side_germ_base_point_in_exterior_closure E l⟩⟩
    infer_instance

end
end EMClassification
#print axioms EMClassification.original_actual_model_windows_global_second_countable