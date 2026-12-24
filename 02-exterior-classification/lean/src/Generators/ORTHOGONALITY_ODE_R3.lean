import TOD4_GRAPH_TIMELIKE_HEIGHT_BOUND_R3
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set
namespace EMClassification
noncomputable section

theorem horizon_generator_scalar_constant_from_zero_deriv
    (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f 0 t) :
    f b = f a := by
  have hMono (g : ℝ → ℝ) (hg : ∀ t ∈ Icc a b, HasDerivAt g 0 t) :
      g a ≤ g b := by
    have hC : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
    have hM : MonotoneOn g (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hC
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg t (Ioo_subset_Icc_self ht)).deriv]
    exact hM (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have h₁ := hMono f hf
  have h₂ := hMono (-f) (fun t ht => by simpa only [neg_zero] using (hf t ht).neg)
  change -f a ≤ -f b at h₂
  linarith only [h₁,h₂]

theorem horizon_generator_scalar_ode_preserves_orthogonality
    (f κ K : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (κ t) t)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (κ t*f t) t)
    (h0 : f a = 0) : f b = 0 := by
  let F := fun t : ℝ => Real.exp (-K t)*f t
  have hF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F 0 t := by
    have he := ((hK t ht).neg.exp).mul (hf t ht)
    convert he using 1
    ring
  have hx := horizon_generator_scalar_constant_from_zero_deriv F a b hab hF
  dsimp [F] at hx
  rw [h0,mul_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'

end
end EMClassification
#print axioms EMClassification.horizon_generator_scalar_ode_preserves_orthogonality
