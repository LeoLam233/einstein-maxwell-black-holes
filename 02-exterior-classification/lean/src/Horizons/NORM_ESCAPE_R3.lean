import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

/-- Absence of a converging subsequence forces the actual
finite-dimensional return-derivative norms to escape, not merely
to be unbounded. -/
theorem horizon_tendsto_norm_of_no_subsequence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : ℕ → E)
    (hNo : ¬ ∃ A : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (D ∘ σ) atTop (𝓝 A)) :
    Tendsto (fun n => ‖D n‖) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  by_contra hn
  have hOften : ∃ᶠ n in atTop, D n ∈ closedBall (0:E) R := by
    have hh : ∃ᶠ n in atTop, ¬ R ≤ ‖D n‖ := by simpa only [Filter.Frequently, not_not] using hn
    exact hh.mono (fun n h => mem_closedBall.mpr (by rw [dist_zero_right]; exact (lt_of_not_ge h).le))
  obtain ⟨A,_,σ,hσ,hA⟩ := tendsto_subseq_of_frequently_bounded
    (isBounded_closedBall (x:=(0:E)) (r:=R)) hOften
  exact hNo ⟨A,σ,hσ,hA⟩

end EMClassification
#print axioms EMClassification.horizon_tendsto_norm_of_no_subsequence
