import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PAST_ORDINARY_PHYSICAL_BUFFER_R4
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_H_PHYSICAL_BUFFER_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.original_exterior_actual_physical_buffer_at_all_closure
    (H : ClassificationInput (M:=M) (S:=S)) {p : M} (hp : p ∈ closure H.outside) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' W ⊆ K := by
  by_cases hE : p ∈ H.outside
  · let E := (chartAt SpaceTimeModel p).restrOpen H.outside H.actualOutside_isOpen
    have hpE : p ∈ E.source := ⟨mem_chart_source SpaceTimeModel p,hE⟩
    exact original_actual_one_convex_chart_produces_physical_buffer H.outside p E hpE univ isOpen_univ
      convex_univ (fun _ h => iff_of_true h.2 (mem_univ _))
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hOut : H.outside = P ∩ F := rfl
  have hP : p ∈ closure P := by rw [hOut] at hp; exact closure_mono inter_subset_left hp
  have hF : p ∈ closure F := by rw [hOut] at hp; exact closure_mono inter_subset_right hp
  by_cases hP' : p ∈ P
  · have hN : p ∉ F := fun hF' => hE (hOut.symm ▸ ⟨hP',hF'⟩)
    exact H.original_visible_past_horizon_has_actual_exterior_physical_buffer
      ⟨hF,fun h => hN (interior_subset h)⟩ hP'
  by_cases hF' : p ∈ F
  · exact H.original_visible_future_horizon_has_actual_exterior_physical_buffer
      ⟨hP,fun h => hP' (interior_subset h)⟩ hF'
  · exact H.original_closed_horizon_intersection_has_actual_physical_buffer
      ⟨hP,fun h => hP' (interior_subset h)⟩ ⟨hF,fun h => hF' (interior_subset h)⟩ hp

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_exterior_actual_physical_buffer_at_all_closure