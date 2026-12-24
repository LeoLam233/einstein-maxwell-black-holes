import TOD6_OTHER_END_ACTUAL_NO_COFINAL_CORNERS_BOUNDS_OWN_COMPONENT_BOUNDARY_R7
import TOD6_OTHER_END_ACTUAL_UNBOUNDED_COMPONENT_GIVES_GENUINE_COFINAL_BOUNDARY
import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_CORNER_STATE_EXISTS
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1750000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Escape of this original cut component produces arbitrarily far genuine
two-sheet states of this very component. There is no independent assumption
that its boundary, or its corner locus, is unbounded. -/
theorem ClassificationInput.other_end_actual_unbounded_component_has_cofinal_complete_corner_states
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (r₀ t₀ : ℝ)
    (hDis : Disjoint (endTail E.ι r₀) (endTail H.selectedEnd.ι t₀))
    (hCof : ∀ a : ℝ, ∃ u : SpaceModel, a < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u)
    (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∀ a : ℝ, ∃ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s,
      a < ‖c.x‖ ∧ E.R₀ < ‖c.x‖ := by
  let Q := H.arbitraryOriginalKIDEnd E
  obtain ⟨K,hK,hState⟩ := Q.other_end_actual_original_component_corner_state_exists s hs
  have hBd := H.other_end_actual_unbounded_component_produces_distant_genuine_labelled_boundary
    x₀ hx₀ E r₀ t₀ hDis hCof
  intro a
  by_contra h
  have hOrd (y : SpaceModel) (hy : max a K < ‖y‖)
      (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
      (he : l.point = E.ι y) (ho : l.point ∉ H.outside)
      (hCl : l ∈ closure {k | ∃ q ∈ H.cutComponent x₀, q.val=k.point}) :
      ¬(l.point ∈ H.HplusClosed ∧ l.point ∈ H.HminusClosed) := by
    intro hBoth
    obtain ⟨c,hx,_⟩ := hState y ((le_max_right _ _).trans_lt hy) x₀ l he ho hCl hBoth.1 hBoth.2
    apply h
    refine ⟨c,?_,?_⟩
    · rw [hx]; exact (le_max_left _ _).trans_lt hy
    · rw [hx]; exact hK.trans_lt ((le_max_right _ _).trans_lt hy)
  obtain ⟨R,hR⟩ := Q.other_end_actual_no_cofinal_corners_bounds_own_component_boundary
    x₀ hx₀ r₀ t₀ hDis (max a K) hOrd
  obtain ⟨y,hy,_,l,he,ho,hCl⟩ := hBd R
  exact hR y hy l he ho hCl

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_unbounded_component_has_cofinal_complete_corner_states
