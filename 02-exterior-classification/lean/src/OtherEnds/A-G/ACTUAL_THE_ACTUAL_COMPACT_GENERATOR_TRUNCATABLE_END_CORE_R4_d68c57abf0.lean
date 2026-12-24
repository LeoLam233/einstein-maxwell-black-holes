import TOD6_OTHER_END_ACTUAL_DISJOINT_ORIGINAL_END_RADIAL_EXCLUSION_GIVES_TRUE_COMPACT_BOUNDARY_FROM_THE_GENUINE_TRUNCATABLE_CORE
import TOD6_OTHER_END_ACTUAL_ONE_ORIGINAL_END_CANNOT_HAVE_COFINAL_GENUINE_CORNERS_AND_UNIFORM_ANGLE_COALESCENCE_R7
import TOD6_OTHER_END_ACTUAL_ORIGINAL_FINITE_SITES_REDUCE_TO_GENUINE_COFINAL_SMALL_ANGLES_R4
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


/-- The individual selected component, each original end, its true
horizon gap, and the compact generator label set now refer to the
same raw H. The finite end-core topology is still explicitly separated
from the weaker baseline set-cover axiom. -/
theorem ClassificationInput.other_end_actual_native_generator_boundary_is_compact_from_the_original_end_core
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore)
    (x₀ : H.outside) (hx₀ : x₀∈H.cutInExterior) :
    (∀ r>H.R, IsCompact (closure {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      (∃ p∈H.cutComponent x₀,l.point=p.val) ∧ l.point∉endTail H.selectedEnd.ι r})) ∧
    IsCompact (closure (H.otherEndActualSeparatedOriginalCut x₀) \ H.otherEndActualSeparatedOriginalCut x₀) := by
  classical
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  apply H.other_end_actual_disjoint_site_radius_bounds_with_the_genuine_core_make_the_true_generator_boundary_compact hCore x₀ hx₀
  intro j R _ hDis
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
#print axioms EMClassification.ClassificationInput.other_end_actual_native_generator_boundary_is_compact_from_the_original_end_core
