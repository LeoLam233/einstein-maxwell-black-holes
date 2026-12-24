import TOD6_OTHER_END_ACTUAL_SELECTED_ESCAPES_AMBIENT_COMPACT_R3
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_ANNULUS
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_selected_far_tail_misses_same_fixed_site_sphere
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (b : ℝ) (hb : E.R₀ < b) :
    ∃ r > H.R, Disjoint (H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖})
      (E.ι '' {y : SpaceModel | ‖y‖ = b}) := by
  let S₀ : Set SpaceModel := {y | ‖y‖ = b}
  have hS : IsCompact S₀ := by
    have he : S₀ = Metric.sphere 0 b := by
      ext y
      change (‖y‖ = b) ↔ dist y 0 = b
      rw [dist_zero_right]
    rw [he]
    exact isCompact_sphere _ _
  have hC : IsCompact (E.ι '' S₀) := hS.image_of_continuousOn
    (E.smooth.continuousOn.mono (fun y hy => by
      change ‖y‖ = b at hy
      change E.R₀ < ‖y‖
      rw [hy]
      exact hb))
  obtain ⟨R,hR,hEsc⟩ := H.other_end_actual_selected_escaping_labels_avoid_every_ambient_compact
    (E.ι '' S₀) hC
  refine ⟨R+1,hR.trans (lt_add_one _),Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hHit
  exact hEsc x ((lt_add_one R).trans_le hx) hHit

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_far_tail_misses_same_fixed_site_sphere


