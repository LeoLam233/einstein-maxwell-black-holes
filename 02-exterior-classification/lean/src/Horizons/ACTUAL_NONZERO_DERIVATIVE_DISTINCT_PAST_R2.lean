import TOD6_HORIZON_ACTUAL_ORIGINAL_NULL_PHASE_CAUSAL_REACH_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero true derivative gives a distinct original point
arbitrarily close on the past side. -/
theorem horizon_actual_nonzero_derivative_distinct_past
    (f : ℝ → E) (t : ℝ) (v : E) (hf : HasDerivAt f v t) (hv : v ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Ioo (t-ε) t, f s ≠ f t := by
  by_contra! h
  let a := t-ε/2
  have ha : a < t := by dsimp [a]; linarith
  have hConst : EqOn f (fun _ => f t) (Icc a t) := by
    intro s hs
    rcases hs.2.eq_or_lt with he|he
    · rw [he]
    · exact h s ⟨by dsimp [a] at hs; linarith only [hs.1,hε],he⟩
  have hD : HasDerivWithinAt f 0 (Icc a t) t :=
    (hasDerivWithinAt_const (s := Icc a t) (x := t) (c := f t)).congr hConst rfl
  have hUnique : UniqueDiffWithinAt ℝ (Icc a t) t := uniqueDiffOn_Icc ha t ⟨ha.le,le_rfl⟩
  exact hv ((hf.hasDerivWithinAt.derivWithin hUnique).symm.trans (hD.derivWithin hUnique))

end
end EMClassification
#print axioms EMClassification.horizon_actual_nonzero_derivative_distinct_past
