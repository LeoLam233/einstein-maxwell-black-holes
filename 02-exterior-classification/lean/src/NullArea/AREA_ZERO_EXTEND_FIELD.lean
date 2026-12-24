import NULL_AREA_DIVERGENCE_FINITE_PARTITION_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- An actual weighted coordinate field, extended by zero, is globally
Cⁿ as soon as its compact support is inside the regular chart.
Nothing is required of the arbitrary chart extension of the metric. -/
theorem nullArea_contDiff_of_support_inside {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {V : E → F} {K O : Set E}
    (hK : IsClosed K) (hKO : K ⊆ O) (hs : support V ⊆ K)
    (hV : ∀ x ∈ O, ContDiffAt ℝ n V x) :
    ContDiff ℝ n V := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ O
  · exact hV x hx
  · have hk : x ∈ Kᶜ := fun hh => hx (hKO hh)
    have he : V =ᶠ[𝓝 x] (0 : E → F) := by
      filter_upwards [hK.isOpen_compl.eventually_mem hk] with y hy
      by_contra hne
      exact hy (hs hne)
    exact contDiffAt_const.congr_of_eventuallyEq he

end EMClassification
#print axioms EMClassification.nullArea_contDiff_of_support_inside
