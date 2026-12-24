import TOD6_HORIZON_LIMIT_ISOMETRY_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Package the genuine pointwise return maps as a sequence of
linear equivalences. The selected maps agree with the original
differentials eventually, and arbitrary early terms do not affect
the norm or boost limit. -/
theorem horizon_eventual_invertible_isometry_sequence
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (C : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (D : ℕ → E →L[ℝ] E)
    (hND : ∀ u, (∀ v, B u v = 0) → u = 0)
    (hMetric : ∀ᶠ n in atTop, ∀ u v, C n (D n u) (D n v) = B u v) :
    ∃ L : ℕ → E ≃L[ℝ] E, ∀ᶠ n in atTop, (L n).toContinuousLinearMap = D n := by
  classical
  let L : ℕ → E ≃L[ℝ] E := fun n =>
    if h : ∃ A : E ≃L[ℝ] E, A.toContinuousLinearMap = D n then h.choose
    else ContinuousLinearEquiv.refl ℝ E
  refine ⟨L,?_⟩
  filter_upwards [hMetric] with n hn
  have h := horizon_limit_isometry_invertible B (C n) (D n) hn hND
  simp only [L,dite_eq_left h]
  exact h.choose_spec

end
end EMClassification
#print axioms EMClassification.horizon_eventual_invertible_isometry_sequence

