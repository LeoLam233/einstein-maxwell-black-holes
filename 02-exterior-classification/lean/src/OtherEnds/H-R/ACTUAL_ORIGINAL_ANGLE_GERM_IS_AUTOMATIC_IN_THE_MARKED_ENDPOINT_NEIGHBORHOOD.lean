import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_PERSISTENT_ONE_BRANCH_DETECTS_WINDOW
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


/-- Near its own label, a physical corner room reads the same exterior
germ just from the label topology. No matching-germ hypothesis is
imposed on an arriving marked prefix. -/
theorem OtherEndOriginalCornerSheetRoom.native_same_side_germ_is_automatic_in_a_label_neighborhood
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s : ℝ}
    (B : OtherEndOriginalCornerSheetRoom Q x₀ s) :
    ∀ᶠ l in 𝓝 B.c.l, l.point ∈ B.W ∧ l.germ=𝓝[B.A] l.point := by
  let U := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels Q.raw.outside) B.W B.A
  have hOp : IsOpen U := OriginalExteriorSideGerm.isOpen_side_window B.W B.A B.W_open B.A_open
  have hp : B.c.l.point∈B.W := B.c.marked.symm ▸ B.here
  have hg : B.A∈B.c.l.germ := by rw [B.germ]; exact self_mem_nhdsWithin
  have hU : B.c.l∈U := ⟨hp,hg⟩
  filter_upwards [hOp.mem_nhds hU] with l hl
  exact ⟨hl.1,(original_actual_persistent_one_branch_detects_same_side_window
    Q.raw.outside B.W B.A B.persist l hl).2⟩

end
end EMClassification
#print axioms EMClassification.OtherEndOriginalCornerSheetRoom.native_same_side_germ_is_automatic_in_a_label_neighborhood
