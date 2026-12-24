import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_COMPACT_GENERATOR_BOUNDARY_REDUCES_EXACTLY_TO_THE_ORIGINAL_TRUNCATABLE_END_CORE_R4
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


theorem ClassificationInput.other_end_actual_disjoint_original_site_has_radial_bound_from_the_physical_fields
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) (hx₀ : x₀∈H.cutInExterior)
    (j : Fin H.endCount) (R : ℝ)
    (hDis : Disjoint (endTail (H.finiteEnds j).ι (H.finiteEnds j).R₀) (endTail H.selectedEnd.ι R)) :
    ∃ b : ℝ, ∀ u : SpaceModel, (H.finiteEnds j).R₀<‖u‖ →
      (∃ p∈H.cutComponent x₀,p.val=(H.finiteEnds j).ι u) → ‖u‖≤b := by
  classical
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let E := H.finiteEnds j
  have hn : ¬∀ b : ℝ, ∃ u : SpaceModel, b<‖u‖ ∧ E.R₀<‖u‖ ∧ ∃ p∈H.cutComponent x₀, p.val=E.ι u := by
    intro hAll
    have hC := H.other_end_actual_unbounded_component_has_cofinal_complete_corner_states E x₀ hx₀ E.R₀ R hDis hAll 1 (Or.inl rfl)
    have hG := H.other_end_actual_coalescence_on_all_original_component_corner_states E x₀ hx₀ R hDis hAll 1 (Or.inl rfl)
    exact H.other_end_actual_original_cofinal_corners_and_physical_uniform_coalescence_are_incompatible E x₀ 1 (Or.inl rfl)
      (fun b => by obtain ⟨c,hc,_⟩ := hC b; exact ⟨c,hc⟩) hG
  obtain ⟨b,hb⟩ := Classical.not_forall.mp hn
  exact ⟨b,fun u hu hP => le_of_not_gt (fun h => hb ⟨u,h,hu,hP⟩)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_disjoint_original_site_has_radial_bound_from_the_physical_fields
