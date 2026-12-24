import TOD6_HORIZON_GENERATOR_RADIAL_PARALLEL_FACTOR
import TOD6_HORIZON_GENERATOR_RADIAL_PARALLEL_CROSS_DERIVATIVE_R3

open Set Function
namespace EMClassification

/-- Ordinary first derivative form of the exact mixed covariant law.
    Use it before exposing the fact that W is the chart read of ∇ₛK. -/
theorem horizon_actual_radial_longitudinal_factor_of_written_derivative
    (G : Cov2) (c : ℝ → GeodesicState)
    (K W dW : ℝ → SpaceTimeModel) (κ : ℝ)
    (hΓ : ContinuousOn (fun s => chartGamma G (c s).1 (c s).2) (Icc (0:ℝ) 1))
    (hK : ParallelAlong G c K)
    (hW : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt W (dW s) s)
    (hEq : ∀ s ∈ Icc (0:ℝ) 1,
      dW s + chartGamma G (c s).1 (c s).2 (W s) = 0)
    (h₀ : W 0 = κ • K 0) :
    ∀ s ∈ Icc (0:ℝ) 1, W s = κ • K s := by
  refine horizon_generator_parallel_radial_constant_factor G c K W κ hΓ hK ?_ h₀
  intro s hs
  have he := hEq s hs
  have hD : dW s = 0-chartGamma G (c s).1 (c s).2 (W s) := by
    calc
      _ = (dW s + chartGamma G (c s).1 (c s).2 (W s)) -
            chartGamma G (c s).1 (c s).2 (W s) := by abel
      _ = _ := by rw [he]
  exact (hW s hs).congr_deriv hD

end EMClassification
#print axioms EMClassification.horizon_actual_radial_longitudinal_factor_of_written_derivative