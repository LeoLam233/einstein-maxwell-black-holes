import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter
open scoped Topology
namespace EMClassification

/-- There is no sign assumption on the derivative: the physical
right-hand segment stays in a closed sublevel and it is transverse. -/
theorem other_end_actual_nonzero_radial_derivative_is_strictly_negative_from_closed_one_sided_contact
    (f : ℝ→ℝ) (v:ℝ) (hf : HasDerivAt f v 0) (h0:f 0=0) (hn:v≠0)
    (hLe : ∀ᶠ r in 𝓝[>] (0:ℝ), f r≤0) : v<0 := by
  have hSlope := hasDerivAt_iff_tendsto_slope.mp hf
  have hL : Tendsto (slope f 0) (𝓝[>] (0:ℝ)) (𝓝 v) := hSlope.mono_left
    (nhdsWithin_mono 0 (fun y (hy : y∈Ioi (0:ℝ)) => (show y∉({0}:Set ℝ) from ne_of_gt hy)))
  have hNonpos : ∀ᶠ r in 𝓝[>] (0:ℝ), slope f 0 r≤0 := by
    filter_upwards [hLe,self_mem_nhdsWithin] with r hr hp
    have hpos : 0 < r := hp
    rw [slope_def_module,sub_zero,h0,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) hr
  exact lt_of_le_of_ne (le_of_tendsto hL hNonpos) hn

end EMClassification
#print axioms EMClassification.other_end_actual_nonzero_radial_derivative_is_strictly_negative_from_closed_one_sided_contact
