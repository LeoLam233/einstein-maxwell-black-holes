import TOD6_OTHER_END_ACTUAL_TRUE_DOUBLY_MARKED_CORNER_LABELS_IN_A_PHYSICAL_ANNULUS_ARE_COMPACT
import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Every label in the compact doubly incident annulus has its own
original marked sheet room, at the same continuously recovered point.
No attached angle atlas or auxiliary end chart is supplied as input. -/
theorem OriginalKIDEndContext.other_end_actual_all_original_annular_corner_labels_have_native_rooms_at_their_same_continuous_coordinates
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ A ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ r R : ℝ, A<r →
      let K := Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ r R ∩
        {l | l.point∈Q.raw.HplusClosed ∧ l.point∈Q.raw.HminusClosed}
      IsCompact K ∧ ∃ G : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → SpaceModel,
        ContinuousOn G K ∧ ∀ l∈K, r≤‖G l‖ ∧ ‖G l‖≤R ∧ l.point=Q.selectedEnd.ι (G l) ∧
          ∃ B : OtherEndOriginalCornerSheetRoom Q x₀ s, B.c.x=G l ∧ B.c.l=l := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨A,hA,hRoom⟩ := Q.other_end_actual_chosen_component_corner_has_one_signed_sheet_and_eigenrow_room s hs
  refine ⟨A,hA,?_⟩
  intro x₀ r R hr K
  obtain ⟨hK,G,hG,hPos⟩ := Q.raw.other_end_actual_annular_retained_original_double_horizon_carrier_is_compact
    Q.selectedEnd x₀ r R (hA.trans_lt hr)
  refine ⟨hK,G,hG,?_⟩
  intro l hl
  obtain ⟨h₁,h₂,h₃⟩ := hPos l hl
  have hClSet : {k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) | ∃ t∈Q.raw.cutComponent x₀,t.val=k.point} =
      {k | ∃ t∈Q.raw.cutComponent x₀,k.point=t.val} := by
    ext k; constructor <;> rintro ⟨q,hq,he⟩ <;> exact ⟨q,hq,he.symm⟩
  refine ⟨h₁,h₂,h₃,?_⟩
  exact hRoom (G l) (hr.trans_le h₁) x₀ l h₃ hl.1.2 (hClSet.symm ▸ hl.1.1.2) hl.2.1 hl.2.2

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_all_original_annular_corner_labels_have_native_rooms_at_their_same_continuous_coordinates
