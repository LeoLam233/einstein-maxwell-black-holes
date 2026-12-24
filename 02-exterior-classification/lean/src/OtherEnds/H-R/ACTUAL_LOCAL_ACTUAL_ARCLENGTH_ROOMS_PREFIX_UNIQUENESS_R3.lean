import TOD6_OTHER_END_ACTUAL_TWO_ORIENTED_ARCS_SAME_CLOCK_AGREE_R2
import TOD6_OTHER_END_ACTUAL_ORIENTED_TIMED_PREFIX_UNIQUENESS_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Matching physical arclength rooms imply agreement of two entire
timed prefixes. At an endpoint the same formula is tested on the
relative one-sided interval, not by inserting a second orbit. -/
theorem other_end_actual_timed_prefix_from_local_same_arclength_rooms
    (F G : ℝ → X) (a b : ℝ) (hab : a ≤ b) (h0 : F a = G a)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hRoom : ∀ u ∈ Icc a b, F u = G u →
      ∃ c d : ℝ, c < d ∧ u ∈ Icc c d ∧ Icc c d ∈ 𝓝[Icc a b] u ∧
        ∃ (clock : X → ℝ) (read : ℝ → X) (σ : ℝ),
          ContinuousOn (clock ∘ F) (Icc c d) ∧ ContinuousOn (clock ∘ G) (Icc c d) ∧
          (∀ s ∈ Ioo c d, HasDerivAt (clock ∘ F) σ s) ∧
          (∀ s ∈ Ioo c d, HasDerivAt (clock ∘ G) σ s) ∧
          (∀ s ∈ Icc c d, read (clock (F s)) = F s) ∧
          (∀ s ∈ Icc c d, read (clock (G s)) = G s)) :
    EqOn F G (Icc a b) := by
  apply other_end_actual_oriented_time_prefix_agrees_on_overlap F G a b hab h0 hF hG
  intro u hu hEq
  obtain ⟨c,d,hcd,huC,hN,clock,read,σ,hFC,hGC,hFD,hGD,hFR,hGR⟩ := hRoom u hu hEq
  have hN' : ∀ᶠ s in 𝓝[Icc a b] u, s ∈ Icc c d := hN
  exact hN'.mono (other_end_actual_two_oriented_arcs_same_arclength_chart_agree
    clock read F G c d u σ hcd huC hEq hFC hGC hFD hGD hFR hGR)

end
end EMClassification
#print axioms EMClassification.other_end_actual_timed_prefix_from_local_same_arclength_rooms
