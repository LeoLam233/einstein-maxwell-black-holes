import TOD6_HORIZON_GENERATOR_PIECEWISE_FINITE_HALF_WIDTHS

open Set
namespace EMClassification

/-- The output of the physical affine reparameterization at the
    terminal value of a partial lift supplies the two half-widths.
    Its fields refer to the same original r and screen b. -/
theorem horizon_actual_piecewise_partial_lift_wall_bounds
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (C T M c rStar bStar : ℝ) (hC : 0 ≤ C) (hT : 0 < T) (hM : 0 ≤ M)
    (hc : 0 < c) (hr : 0 < rStar) (hb : 0 < bStar) :
    ∃ r₀ > 0, ∀ (q : ℝ × (B × ℝ)) (K : Finset ℝ)
      (P u du : ℝ → ℝ) (β dβ : ℝ → B) (t : ℝ),
      0 ≤ t → t ≤ T → u 0 = r₀ → β 0 = 0 →
      (∀ s ∈ Icc 0 t, P s ≤ M) →
      ContinuousOn β (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, s ∉ K → HasDerivAt β (dβ s) s) →
      (∀ s ∈ Icc 0 t, 0 < u s) →
      ContinuousOn u (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, s ∉ K → HasDerivAt u (du s) s) →
      (∀ s ∈ Ioo 0 t, s ∉ K → du s ≤ C*(u s)^2-c*‖dβ s‖^2) →
      q.2.1 = β t → q.2.2 = P t*u t →
      ‖q.2.1‖ < bStar/2 ∧ q.2.2 < rStar/2 := by
  obtain ⟨r₀,hr₀,H⟩ := horizon_generator_finite_parametric_tube_piecewise_half_widths_without_speed_integrability
    (E:=B) C T M c rStar bStar hC hT hM hc hr hb
  refine ⟨r₀,hr₀,?_⟩
  intro q K P u du β dβ t h₀ ht hi hβ hP hCβ hDβ hPos hCu hDu hI eβ er
  have ⟨hR,hB⟩ := H K P u du β dβ t h₀ ht hi hβ hP hCβ hDβ hPos hCu hDu hI
  rw [eβ,er]
  exact ⟨hB,hR⟩

end EMClassification
#print axioms EMClassification.horizon_actual_piecewise_partial_lift_wall_bounds