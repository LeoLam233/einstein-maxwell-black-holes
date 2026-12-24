import TOD6_OTHER_END_ACTUAL_COFINAL_CORE_AND_BOUNDED_OTHER_SITES_TRUNCATE_R2
import TOD6_OTHER_END_ACTUAL_SELECTED_MATCHES_FINITE_SITE_COFINALLY_R4
import TOD6_OTHER_END_ACTUAL_SEPARATED_BOUNDARY_COMPACT_FROM_TRUNCATED_R6
import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3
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


/-- Connect the correctly matched finite end to the selected marking in
both cofinal directions, not merely to the index from a different
existential. With the literal truncatable end-core interpretation, the
same original cut and its generator boundary are now compact. -/
theorem ClassificationInput.other_end_actual_disjoint_site_radius_bounds_with_the_genuine_core_make_the_true_generator_boundary_compact
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore)
    (x₀ : H.outside) (hx₀ : x₀∈H.cutInExterior)
    (hNo : ∀ j : Fin H.endCount, ∀ R>H.R,
      Disjoint (endTail (H.finiteEnds j).ι (H.finiteEnds j).R₀) (endTail H.selectedEnd.ι R) →
      ∃ b : ℝ, ∀ u : SpaceModel, (H.finiteEnds j).R₀<‖u‖ →
        (∃ p∈H.cutComponent x₀,p.val=(H.finiteEnds j).ι u) → ‖u‖≤b) :
    (∀ r>H.R, IsCompact (closure {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      (∃ p∈H.cutComponent x₀,l.point=p.val) ∧ l.point∉endTail H.selectedEnd.ι r})) ∧
    IsCompact (closure (H.otherEndActualSeparatedOriginalCut x₀) \ H.otherEndActualSeparatedOriginalCut x₀) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨i,⟨R,hR,hFit⟩,hBack⟩ := H.other_end_actual_selected_matches_one_finite_site_cofinally
  have hTr (r : ℝ) (hr : H.R<r) :
      IsCompact (closure {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
        (∃ p∈H.cutComponent x₀,l.point=p.val) ∧ l.point∉endTail H.selectedEnd.ι r}) := by
    obtain ⟨b,_,hB⟩ := hBack r hr
    exact H.other_end_actual_known_cofinal_core_and_bounded_other_sites_truncate hCore x₀ r i b hB
      (fun j hj => hNo j R hR ((H.end_tails_disjoint hj).mono_right hFit))
  obtain ⟨r,hr,hC⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  exact ⟨hTr,H.other_end_actual_separated_boundary_compact_from_truncated_cut x₀ hx₀ r hr (hC r le_rfl) (hTr r hr)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_disjoint_site_radius_bounds_with_the_genuine_core_make_the_true_generator_boundary_compact
