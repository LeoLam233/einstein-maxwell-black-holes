import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_FULL_TOPOLOGY
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- All original separated labels over a closed radial annulus of any
actual initial end are physically compact. No chosen-chart properness
or end compactification is assumed. -/
theorem ClassificationInput.other_end_actual_original_labels_over_closed_annulus_compact
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r R : ℝ) (hr : E.R₀ < r) :
    IsCompact {u : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      u.point ∈ E.ι '' {x : SpaceModel | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}} := by
  let _ := H.hausdorff
  let A : Set SpaceModel := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hA : A = closedBall 0 R ∩ {x : SpaceModel | r ≤ ‖x‖} := by
    ext x
    simp only [A,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right]
    exact and_comm
  have hAcompact : IsCompact A := by
    rw [hA]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hIm : IsCompact (E.ι '' A) := hAcompact.image_of_continuousOn
    (E.smooth.continuousOn.mono (fun _ hx => hr.trans_le hx.1))
  let C : Set ↥(closure H.outside) := Subtype.val ⁻¹' (E.ι '' A)
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff]
    have hEq : Subtype.val '' C = (E.ι '' A) ∩ closure H.outside := by
      ext p
      exact ⟨fun ⟨q,hq,he⟩ => he ▸ ⟨hq,q.2⟩,fun h => ⟨⟨p,h.2⟩,h.1,rfl⟩⟩
    rw [hEq]
    exact hIm.inter_right isClosed_closure
  exact H.original_exterior_actual_separated_projection_compact_preimage C hC

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_labels_over_closed_annulus_compact