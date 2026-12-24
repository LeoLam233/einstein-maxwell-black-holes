import TOD6_OTHER_END_ACTUAL_PHYSICAL_CLOSED_ANNULUS_COMPACT_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The same corner labels approached from the chosen real cut
component are compact over every fixed closed remote annulus. The
closed intersection is taken on the original separated label space,
so coincident ambient corner points do not lose their distinct labels. -/
theorem ClassificationInput.other_end_actual_same_component_corner_labels_compact_annulus
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (r R : ℝ) (hr : E.R₀ < r) :
    IsCompact {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      l.point ∈ E.ι '' {x : SpaceModel | r ≤ ‖x‖ ∧ ‖x‖ ≤ R} ∧
      l ∈ closure {w | ∃ p ∈ H.cutComponent x₀, w.point = p.val} ∧
      l.point ∈ H.HplusClosed ∩ H.HminusClosed} := by
  let X := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let π : X → M := OriginalExteriorSideGerm.point
  let A : Set X := {l | l.point ∈ E.ι '' {x : SpaceModel | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}}
  let D : Set X := {w | ∃ p ∈ H.cutComponent x₀, w.point = p.val}
  have hA : IsCompact A := H.other_end_actual_original_labels_over_closed_annulus_compact E r R hr
  have hF : IsClosed (H.HplusClosed ∩ H.HminusClosed) :=
    isClosed_frontier.inter isClosed_frontier
  have hC : IsClosed (closure D ∩ π ⁻¹' (H.HplusClosed ∩ H.HminusClosed)) :=
    isClosed_closure.inter (hF.preimage OriginalExteriorSideGerm.point_continuous)
  exact hA.inter_right hC

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_component_corner_labels_compact_annulus
