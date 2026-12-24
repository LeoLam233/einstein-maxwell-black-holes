import TOD6_HORIZON_GENERATOR_ORTHOGONALITY_ODE_R3
import TOD6_HORIZON_ACTUAL_PREGEODESIC_TANGENT_DERIVATIVE_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_generator_frame_perp_preserved
    (G : Cov2) (γ L E : ℝ → SpaceTimeModel) (κ K ρ : ℝ → ℝ)
    (a b : ℝ) (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, MetricConnectionAt G (γ t))
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (L t) t)
    (hL : ∀ t ∈ Icc a b, DifferentiableAt ℝ L t)
    (hE : ∀ t ∈ Icc a b, DifferentiableAt ℝ E t)
    (hNull : ∀ t ∈ Icc a b, chartB G (γ t) (L t) (L t) = 0)
    (hRad : ∀ t ∈ Icc a b, deriv L t + chartGamma G (γ t) (L t) (L t) = κ t • L t)
    (hFrame : ∀ t ∈ Icc a b, deriv E t + chartGamma G (γ t) (L t) (E t) = ρ t • L t)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (κ t) t)
    (h0 : chartB G (γ a) (L a) (E a) = 0) :
    chartB G (γ b) (L b) (E b) = 0 := by
  let f := fun t => chartB G (γ t) (L t) (E t)
  apply horizon_generator_scalar_ode_preserves_orthogonality f κ K a b hab hK _ h0
  intro t ht
  have h := (hM t ht).pair_deriv (hγ t ht) rfl
    (hL t ht).hasDerivAt (hE t ht).hasDerivAt
  rw [hRad t ht,hFrame t ht,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    hNull t ht,mul_zero,add_zero] at h
  exact h

theorem horizon_generator_frame_pair_preserved
    (G : Cov2) (γ L E F : ℝ → SpaceTimeModel) (ρ σ : ℝ → ℝ)
    (a b : ℝ) (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, MetricConnectionAt G (γ t))
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (L t) t)
    (hE : ∀ t ∈ Icc a b, DifferentiableAt ℝ E t)
    (hF : ∀ t ∈ Icc a b, DifferentiableAt ℝ F t)
    (hPerpE : ∀ t ∈ Icc a b, chartB G (γ t) (L t) (E t) = 0)
    (hPerpF : ∀ t ∈ Icc a b, chartB G (γ t) (L t) (F t) = 0)
    (hFrameE : ∀ t ∈ Icc a b, deriv E t + chartGamma G (γ t) (L t) (E t) = ρ t • L t)
    (hFrameF : ∀ t ∈ Icc a b, deriv F t + chartGamma G (γ t) (L t) (F t) = σ t • L t) :
    chartB G (γ b) (E b) (F b) = chartB G (γ a) (E a) (F a) := by
  let f := fun t => chartB G (γ t) (E t) (F t)
  apply horizon_generator_scalar_constant_from_zero_deriv f a b hab
  intro t ht
  have h := (hM t ht).pair_deriv (hγ t ht) rfl
    (hE t ht).hasDerivAt (hF t ht).hasDerivAt
  rw [hFrameE t ht,hFrameF t ht,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    hPerpF t ht,(hM t ht).symm (E t) (L t),hPerpE t ht,mul_zero,mul_zero,add_zero] at h
  exact h

end
end EMClassification
#print axioms EMClassification.horizon_generator_frame_perp_preserved
#print axioms EMClassification.horizon_generator_frame_pair_preserved
