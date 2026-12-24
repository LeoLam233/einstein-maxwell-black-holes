import TOD6_OTHER_END_ACTUAL_EVERY_RETAINED_NATIVE_ANGLE_GAP_READS_ONE_FIXED_SUM_R2
import TOD6_OTHER_END_ACTUAL_BOTH_CANONICAL_SHEET_UNIT_NORMALS_ARE_SAME_NATIVE_HORIZON_DIRECTIONS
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


/-- All genuine rooms for this one remote marked corner read the same
native gap vector w-v, even though the sheet order and scale may change. -/
theorem OriginalKIDEndContext.other_end_actual_marked_small_corner_gap_vector_is_independent_of_the_chosen_room
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B C : OtherEndOriginalCornerSheetRoom Q x₀ s, R<‖B.c.x‖ → R<‖C.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w)<1 →
      C.c.l=B.c.l → C.c.x=B.c.x ∧ C.c.w-C.c.v=B.c.w-B.c.v := by
  obtain ⟨a,ha,hQ⟩ := Q.other_end_actual_near_every_retained_original_corner_the_gap_vector_has_one_native_smooth_representative
  obtain ⟨b,_,hU⟩ := Q.other_end_actual_both_canonical_sheet_units_are_the_original_inward_directions
  let R := max a b
  have hR : Q.selectedEnd.R₀≤R := ha.trans (le_max_left a b)
  refine ⟨R,hR,?_⟩
  intro x₀ s B C hB hC hsB hsC hL
  have he : Q.selectedEnd.ι C.c.x=Q.selectedEnd.ι B.c.x :=
    C.c.marked.symm.trans ((congrArg (fun l => l.point) hL).trans B.c.marked)
  have hX : C.c.x=B.c.x := congrArg Subtype.val (Q.selectedEnd.embedded.injective
    (a₁:=⟨C.c.x,hR.trans_lt hC⟩) (a₂:=⟨B.c.x,hR.trans_lt hB⟩) he)
  have hG : C.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι B.c.x) := hL ▸ B.germ
  have hHere := (hQ x₀ s B ((le_max_left a b).trans_lt hB) hsB).self_of_nhds C hX hG hsC
  obtain ⟨hv,hw⟩ := hU x₀ s B ((le_max_right a b).trans_lt hB)
  refine ⟨hX,?_⟩
  rw [←hHere,hv,hw,sub_eq_add_neg,add_comm]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_marked_small_corner_gap_vector_is_independent_of_the_chosen_room
