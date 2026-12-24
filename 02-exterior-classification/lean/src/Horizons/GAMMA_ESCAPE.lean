import TOD6_HORIZON_BOOST_SCALE_ESCAPE

open Filter Function
open scoped Topology
namespace EMClassification

/-- Source of the eventual strict γ>1 hypothesis of the actual
Lorentz-plane extraction. In fact γ itself escapes to +∞. -/
theorem horizon_gamma_of_return_norm_escape
    (D γ : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    {C : ℝ} (hC : 0 < C)
    (hPos : ∀ᶠ n in atTop, 1 ≤ γ n)
    (hB : ∀ᶠ n in atTop, D n ≤ C*(|γ n|+1)) :
    Tendsto γ atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  have h := tendsto_atTop.mp hD (C*(r+1))
  filter_upwards [h,hPos,hB] with n hdn hγ hbn
  rw [abs_of_nonneg (by linarith : 0 ≤ γ n)] at hbn
  have hh := le_of_mul_le_mul_left (hdn.trans hbn) hC
  linarith only [hh]

end EMClassification
#print axioms EMClassification.horizon_gamma_of_return_norm_escape

