import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TWO_QUADRANTS_EXACT_BRANCH_GERMS_R2
import integration_tod3.RestActualInnerOriginalCornerKillingLapse

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- The true separated boundary label belongs to one ordinary sign or
the simultaneous corner. This uses only closure of the actual common
chronological exterior, no smooth boundary or added causal assumption. -/
theorem other_end_actual_original_marked_boundary_has_ordinary_or_corner
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hOut : l.point ∉ H.outside) :
    (l.point ∈ H.HplusClosed ∧ l.point ∉ H.HminusClosed) ∨
    (l.point ∈ H.HminusClosed ∧ l.point ∉ H.HplusClosed) ∨
    (l.point ∈ H.HplusClosed ∧ l.point ∈ H.HminusClosed) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hC := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have hPF : H.outside = P ∩ F := rfl
  have hP : l.point ∈ closure P := closure_mono (show H.outside ⊆ P by rw [hPF]; exact inter_subset_left) hC
  have hF : l.point ∈ closure F := closure_mono (show H.outside ⊆ F by rw [hPF]; exact inter_subset_right) hC
  by_cases hp : l.point ∈ H.HplusClosed
  · by_cases hm : l.point ∈ H.HminusClosed
    · exact Or.inr (Or.inr ⟨hp,hm⟩)
    · exact Or.inl ⟨hp,hm⟩
  · refine Or.inr (Or.inl ⟨?_,hp⟩)
    have hpIn : l.point ∈ interior P := by
      by_contra he
      exact hp ⟨hP,he⟩
    change l.point ∈ frontier F
    refine ⟨hF,?_⟩
    intro ho
    apply hOut
    change l.point ∈ P ∩ F
    exact ⟨interior_subset hpIn,interior_subset ho⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_marked_boundary_has_ordinary_or_corner