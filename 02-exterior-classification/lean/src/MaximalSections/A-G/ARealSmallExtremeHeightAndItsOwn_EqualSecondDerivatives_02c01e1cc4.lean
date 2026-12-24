import Mathlib.Analysis.Calculus.MeanValue
import C30RTod5TheSameActualOldExtremeAlphaRegraphRetainsItsOrbitAndBecomesUniformlySmallAtItsTrueRescaledRadiusR2

namespace EMClassification.Tod4
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Along each actual finite angular or radial line of the normalized
extreme graph, its own small height and common first Hölder modulus
pay the derivative at the center. No separate second or third
derivative bound for that same graph enters this estimate. -/
theorem c30rTod5_a_real_normalized_height_on_its_fixed_buffer_and_its_own_holder_row_bound_the_same_central_slope
    (f:ℝ→ℝ)(t m K β d:ℝ)(tp:0<t)(K0:0≤K)(β0:0≤β)
    (hC:ContinuousOn f (Icc 0 t))(hD:DifferentiableOn ℝ f (Ioo 0 t))
    (height:∀x∈Icc (0:ℝ) t,|f x|≤m)
    (modulus:∀x∈Ioo (0:ℝ) t,|deriv f x-d|≤K*x^β):
    |d|≤2*m/t+K*t^β:=by
  obtain ⟨x,hx,Dx⟩:=exists_deriv_eq_slope f tp hC hD
  have le₁:|deriv f x|≤2*m/t:=by
    rw [Dx,sub_zero,abs_div,abs_of_pos tp]
    apply div_le_div_of_nonneg_right _ tp.le
    calc
      _≤|f t|+|f 0|:=abs_sub _ _
      _≤m+m:=add_le_add (height _ ⟨tp.le,le_rfl⟩) (height _ ⟨le_rfl,tp.le⟩)
      _=2*m:=by ring
  have le₂:|d-deriv f x|≤K*t^β:=by
    rw [abs_sub_comm]
    exact (modulus _ hx).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le β0) K0)
  calc
    |d|=|(d-deriv f x)+deriv f x|:=by rw [sub_add_cancel]
    _≤|d-deriv f x|+|deriv f x|:=abs_add_le _ _
    _≤K*t^β+2*m/t:=add_le_add le₂ le₁
    _=2*m/t+K*t^β:=add_comm _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_real_normalized_height_on_its_fixed_buffer_and_its_own_holder_row_bound_the_same_central_slope
