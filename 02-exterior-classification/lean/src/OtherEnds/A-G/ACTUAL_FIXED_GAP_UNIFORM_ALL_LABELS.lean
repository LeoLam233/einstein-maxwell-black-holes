import TOD6_OTHER_END_ACTUAL_SAME_SITE_FIXED_GAP_FALSE
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A fixed-gap exclusion on every escaping sequence makes coalescence
uniform over the same actual label space, not merely one chosen curve. -/
theorem other_end_actual_fixed_gap_exclusion_is_uniform_over_labels
    {X : Type*} (r g : X → ℝ)
    (hNo : ∀ ε > 0, ∀ q : ℕ → X, Tendsto (fun n => r (q n)) atTop atTop →
      (∀ n, ε ≤ g (q n)) → False) :
    ∀ ε > 0, ∃ R : ℝ, ∀ q : X, R < r q → g q < ε := by
  classical
  intro ε hε
  by_contra! h
  have hChoice (n : ℕ) : ∃ q, (n:ℝ) < r q ∧ ε ≤ g q := h n
  choose q hRad hGap using hChoice
  have hX : Tendsto (fun n => r (q n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hRad n).le) tendsto_natCast_atTop_atTop
  exact hNo ε hε q hX hGap

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_gap_exclusion_is_uniform_over_labels
