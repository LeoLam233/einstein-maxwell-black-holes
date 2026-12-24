import TOD6_OTHER_END_ACTUAL_UNIFORM_COALESCENCE_ON_COMPLETE_GENUINE_CORNER_STATES_R7
import TOD6_OTHER_END_ACTUAL_UNBOUNDED_COMPONENT_PRODUCES_COFINAL_COMPLETE_CORNER_STATES_R5
import TOD6_OTHER_END_ACTUAL_ORIGINAL_FINITE_SITES_SAME_PROJ_AREA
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

/-- Relative to the one distinguished end determined from the original
input, escape down any of the remaining finite end sites produces actual
arbitrarily distant marked corners, all with vanishing physical angle.
No end-separation or independent corner sequence enters as a premise. -/
theorem ClassificationInput.other_end_actual_every_nondistinguished_original_site_has_the_same_cofinal_small_angle_alternative
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) :
    ∃ i : Fin H.endCount, ∀ j : Fin H.endCount, j ≠ i →
      let E := H.finiteEnds j
      let Q := H.arbitraryOriginalKIDEnd E
      (∀ a : ℝ, ∃ u : SpaceModel, a < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
        ∃ p ∈ H.cutComponent x₀, p.val=E.ι u) →
      ∀ s : ℝ, s=1 ∨ s= -1 →
        (∀ a : ℝ, ∃ c : OtherEndOriginalComponentCornerState Q x₀ s, a < ‖c.x‖ ∧ E.R₀ < ‖c.x‖) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ c : OtherEndOriginalComponentCornerState Q x₀ s,
          R < ‖c.x‖ →
            H.g (E.ι c.x) (mfderiv CutModel STModel E.ι c.x (c.v-c.w))
              (mfderiv CutModel STModel E.ι c.x (c.v-c.w)) < ε^2) := by
  obtain ⟨i,r,_,_,hDis⟩ := H.other_end_actual_selected_tail_fits_one_original_finite_site
  refine ⟨i,?_⟩
  intro j hj E Q hCof s hs
  exact ⟨H.other_end_actual_unbounded_component_has_cofinal_complete_corner_states
      E x₀ hx₀ E.R₀ r (hDis j hj) hCof s hs,
    H.other_end_actual_coalescence_on_all_original_component_corner_states
      E x₀ hx₀ r (hDis j hj) hCof s hs⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_nondistinguished_original_site_has_the_same_cofinal_small_angle_alternative
