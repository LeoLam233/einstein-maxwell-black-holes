import TOD6_HORIZON_BOOST_SCREEN_LIMIT_R3

open Filter Function
open scoped Topology
namespace EMClassification

/-- A norm-divergent physical return sequence whose norm is controlled
by its future time–time coefficient has a diverging positive boost
scale. Exceptional initial terms need not lie in the common chart. -/
theorem horizon_boost_scale_of_norm_escape
    (D γ : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    {C : ℝ} (hC : 0 < C)
    (hPos : ∀ᶠ n in atTop, 1 ≤ γ n)
    (hB : ∀ᶠ n in atTop, D n ≤ C*(|γ n|+1)) :
    Tendsto (fun n => γ n + Real.sqrt (γ n^2-1)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  have h := tendsto_atTop.mp hD (C*(r+1))
  filter_upwards [h,hPos,hB] with n hdn hγ hbn
  rw [abs_of_nonneg (by linarith : 0 ≤ γ n)] at hbn
  have hh := (le_of_mul_le_mul_left (hdn.trans hbn) hC)
  linarith only [hh,Real.sqrt_nonneg (γ n^2-1)]

end EMClassification
#print axioms EMClassification.horizon_boost_scale_of_norm_escape

