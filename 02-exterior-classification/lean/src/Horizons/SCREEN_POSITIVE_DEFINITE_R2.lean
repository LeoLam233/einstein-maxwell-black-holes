import TOD6_HORIZON_SCREEN_POSITIVE_NEAR

open Set Filter
open scoped Topology
namespace EMClassification

/-- Quantitative screen positivity comes from the two actual entries
that are positive at the orthonormal center. -/
theorem horizon_screen_quadratic_positive_near_center
    {X : Type*} [TopologicalSpace X] {x : X}
    {a b d : X → ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hd : ContinuousAt d x)
    (h₁ : a x = 1) (h₂ : b x = 0) (h₃ : d x = 1) :
    ∀ᶠ y in 𝓝 x, ∀ u v : ℝ, (u,v) ≠ (0,0) → 0 < a y*u^2+2*b y*u*v+d y*v^2 := by
  have hA : ∀ᶠ y in 𝓝 x, 0 < a y :=
    ha.tendsto.eventually (isOpen_Ioi.mem_nhds (by change 0 < a x; rw [h₁]; norm_num))
  filter_upwards [hA,horizon_screen_gram_positive_near_center ha hb hd h₁ h₂ h₃] with y ha' hΔ u v hn
  apply (lt_of_mul_lt_mul_left ?_ ha'.le)
  have hE : a y * (a y*u^2+2*b y*u*v+d y*v^2) =
      (a y*u+b y*v)^2 + rayGramDet (a y) (b y) (d y)*v^2 := by
    unfold rayGramDet
    ring
  rw [mul_zero,hE]
  by_cases hv : v = 0
  · have hu : u ≠ 0 := by
      intro h
      exact hn (Prod.ext h hv)
    have hp := sq_pos_of_ne_zero (mul_ne_zero ha'.ne' hu)
    simpa [hv] using hp
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hΔ (sq_pos_of_ne_zero hv))

end EMClassification
#print axioms EMClassification.horizon_screen_quadratic_positive_near_center

