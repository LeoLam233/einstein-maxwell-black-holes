import TOD6_OTHER_END_ACTUAL_COFINAL_ORIGINAL_SMALL_ANGLES_GENERATE_ARBITRARILY_LONG_TRUE_PREFIXES_FROM_ONE_LABEL_R6
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_GLOBAL_LOG_BUDGET_EXCLUDES_COFINAL_UNIFORM_COALESCENCE_FROM_TRUE_PREFIXES_R2
import TOD6_OTHER_END_ACTUAL_REAL_RADIAL_GROWTH_DOMINATES_THE_TRUE_AF_LOG_PRICE_ON_EACH_FINITE_ARC
import TOD6_OTHER_END_ACTUAL_ONLY_MATCHED_REAL_ESCAPE_PREFIXES_CONTRADICT_ORIGINAL_COALESCENCE_R2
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


/-- Uniform physical angle coalescence on a cofinal original marked
component is impossible: choose a single genuine corner, generate
arbitrarily long actual prefixes from it, and integrate the logarithm
of the original common gap with its finite radial cost. -/
theorem ClassificationInput.other_end_actual_original_cofinal_corners_and_physical_uniform_coalescence_are_incompatible
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hCof : ∀ a : ℝ, ∃ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s, a<‖c.x‖)
    (hClose : ∀ ε>0, ∃ b : ℝ, ∀ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s,
      b<‖c.x‖ → H.g (E.ι c.x) (mfderiv CutModel STModel E.ι c.x (c.v-c.w))
        (mfderiv CutModel STModel E.ι c.x (c.v-c.w)) < ε^2) : False := by
  let Q := H.arbitraryOriginalKIDEnd E
  obtain ⟨r,hr,hLong⟩ := Q.other_end_actual_uniform_smallness_makes_arbitrarily_long_true_prefixes_from_one_fixed_label s hs
  exact H.other_end_actual_original_cofinal_corners_and_physical_uniform_coalescence_are_incompatible_from_indefinite_true_prefixes E x₀ s hs hCof hClose
    ⟨r,hr,hLong x₀⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_cofinal_corners_and_physical_uniform_coalescence_are_incompatible
