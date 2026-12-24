import TOD6_OTHER_END_ACTUAL_ORIGINAL_SMALL_CORNER_HAS_INTRINSIC_MARKED_NATIVE_GAP_VECTOR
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


/-- A single coordinate and physical gap attached to the original retained
label. On the remote true small-angle locus these are independent of
all reconstruction choices. Elsewhere the extension is immaterial. -/
theorem OriginalKIDEndContext.other_end_actual_every_remote_genuine_corner_reads_the_same_intrinsic_label_gap_function
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∃ Z : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → SpaceModel × SpaceModel,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
        Z B.c.l=(B.c.x,B.c.w-B.c.v) := by
  classical
  obtain ⟨R,hR,hSame⟩ := Q.other_end_actual_marked_small_corner_gap_vector_is_independent_of_the_chosen_room
  refine ⟨R,hR,?_⟩
  intro x₀ s
  let P (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (z : SpaceModel×SpaceModel) : Prop :=
    ∃ C : OtherEndOriginalCornerSheetRoom Q x₀ s, R<‖C.c.x‖ ∧
      Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w)<1 ∧
      C.c.l=l ∧ z=(C.c.x,C.c.w-C.c.v)
  let Z := fun l => if he : ∃ z, P l z then Classical.choose he else 0
  refine ⟨Z,?_⟩
  intro B hB hSm
  have he : ∃ z, P B.c.l z := ⟨_,B,hB,hSm,rfl,rfl⟩
  obtain ⟨C,hC,hSmC,hL,hZ⟩ := Classical.choose_spec he
  obtain ⟨hX,hG⟩ := hSame x₀ s B C hB hC hSm hSmC hL
  change (if hr : ∃ z, P B.c.l z then Classical.choose hr else 0) = _
  simp only [he,↓reduceDIte]
  rw [hZ,hX,hG]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_every_remote_genuine_corner_reads_the_same_intrinsic_label_gap_function
