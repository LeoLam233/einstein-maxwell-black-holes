import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_CORNER_STATE_EXISTS
import TOD6_OTHER_END_ACTUAL_NATIVE_KILLING_PRESSURE_SMALL_OWN_COMPONENT_R6
import TOD6_OTHER_END_ACTUAL_ALL_FAR_PHYSICAL_CORNER_GAPS_SMALL_R2
import TOD6_OTHER_END_ACTUAL_PHASE_FROM_TWO_SMALL_INWARD_PAIRINGS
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

/-- In a genuinely escaping original component, both directions coalesce
uniformly on every actual marked corner state in the native cut metric.
The four eigenvalue estimates are derived from the same two physical pressures;
they are not additional asymptotic phase assumptions. -/
theorem ClassificationInput.other_end_actual_coalescence_on_all_original_component_corner_states
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (r : ℝ)
    (hDis : Disjoint (endTail E.ι E.R₀) (endTail H.selectedEnd.ι r))
    (hCof : ∀ t : ℝ, ∃ u : SpaceModel, t < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u)
    (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∀ ε > 0, ∃ R : ℝ, ∀ c : OtherEndOriginalComponentCornerState
          (H.arbitraryOriginalKIDEnd E) x₀ s, R < ‖c.x‖ →
      H.g (E.ι c.x) (mfderiv CutModel STModel E.ι c.x (c.v-c.w))
        (mfderiv CutModel STModel E.ι c.x (c.v-c.w)) < ε^2 := by
  let Q := H.arbitraryOriginalKIDEnd E
  let Carrier := OtherEndOriginalComponentCornerState Q x₀ s
  let pos (c : Carrier) := c.x
  let v (c : Carrier) := c.v
  let w (c : Carrier) := c.w
  obtain ⟨b₁,_,P,_,hPair₁,hDecay₁⟩ :=
    Q.other_end_actual_native_killing_pressure_small_on_original_marked_component
      x₀ hx₀ E.R₀ r hDis s hs false
  obtain ⟨b₂,_,P',_,hPair₂,hDecay₂⟩ :=
    Q.other_end_actual_native_killing_pressure_small_on_original_marked_component
      x₀ hx₀ E.R₀ r hDis s hs true
  apply H.other_end_actual_all_far_physical_corner_gaps_are_small E x₀ hx₀ r hDis hCof
    pos v w s hs (fun c => c.data.1) (fun c => c.data.2.1)
  apply Q.other_end_actual_native_phase_from_two_common_inward_pairings pos v w s
    (fun c => -P c.l) (fun c => -P' c.l)
  · intro ε hε
    obtain ⟨R,hR⟩ := hDecay₁ ε hε
    refine ⟨R,?_⟩
    intro c hc
    simpa only [abs_neg] using hR c.x hc c.l c.marked c.outside_boundary c.in_component_closure
  · intro ε hε
    obtain ⟨R,hR⟩ := hDecay₂ ε hε
    refine ⟨R,?_⟩
    intro c hc
    simpa only [abs_neg] using hR c.x hc c.l c.marked c.outside_boundary c.in_component_closure
  · refine ⟨max b₁ b₂,?_⟩
    intro c hc
    obtain ⟨_,_,_,hTrue,h₁,h₂,h₃,h₄,hK,hK'⟩ := c.data
    have he₁ := hPair₁ c.x ((le_max_left _ _).trans_lt hc) c.l c.marked c.outside_boundary c.w hTrue
    have he₂ := hPair₂ c.x ((le_max_right _ _).trans_lt hc) c.l c.marked c.outside_boundary c.w hTrue
    dsimp only
    simpa only [he₁,he₂,neg_neg] using And.intro h₁ (And.intro h₂
      (And.intro h₃ (And.intro h₄ (And.intro hK hK'))))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_coalescence_on_all_original_component_corner_states
