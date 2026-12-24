import TOD6_HORIZON_ACTUAL_ORDINARY_OWN_SMOOTH_SIGNED_BOUNDARY_R5
import TOD6_HORIZON_ACTUAL_PAST_ORDINARY_SIGNED_ON_OWN_BOX_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Ordinary separated boundary labels really lie on the visible
portions of the original sheets. No extra visibility premise. -/
theorem ClassificationInput.other_end_actual_ordinary_label_has_original_visibility
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    (l.point ∉ H.HminusClosed → l.point ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) ∧
    (l.point ∉ H.HplusClosed → l.point ∈ chronoPast H.g H.timeDirection H.saturatedEnd) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hC := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have hPF : H.outside = P ∩ F := rfl
  have hP : l.point ∈ closure P := closure_mono (show H.outside ⊆ P by rw [hPF]; exact inter_subset_left) hC
  have hF : l.point ∈ closure F := closure_mono (show H.outside ⊆ F by rw [hPF]; exact inter_subset_right) hC
  constructor
  · intro h
    have hi : l.point ∈ interior F := by
      by_contra h'
      exact h ⟨hF,h'⟩
    exact interior_subset hi
  · intro h
    have hi : l.point ∈ interior P := by
      by_contra h'
      exact h ⟨hP,h'⟩
    exact interior_subset hi

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_ordinary_label_has_original_visibility