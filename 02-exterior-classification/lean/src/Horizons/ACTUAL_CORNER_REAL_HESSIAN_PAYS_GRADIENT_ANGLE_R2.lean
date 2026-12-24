import TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_LOCAL_HESSIAN
import TOD6_HORIZON_ACTUAL_CORNER_GAP_COMMON_GRADIENT_ANGLE_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The original physical Hessian price gives a uniform nonzero
gradient in the true gap through the Taylor and common-angle
argument, with an explicit smaller ball to keep the actual charts. -/
theorem horizon_corner_true_gap_nonzero_gradient_from_local_hessian
    (d : SpaceModel → ℝ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hD : Continuous d) (h₀ : d 0 = 0)
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖)) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < d x → δ ≤ ‖fderiv ℝ d x‖ := by
  let l := min (R/8) (1/(64*(C+1)))
  have hl : 0 < l := lt_min (by positivity) (by positivity)
  have hLR : l ≤ R/8 := min_le_left .. 
  have hLC : l ≤ 1/(64*(C+1)) := min_le_right ..
  have hProduct : l*(64*(C+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hLC
  have hShort : l ≤ 1/8 := by nlinarith only [hProduct,mul_nonneg hl.le hC]
  have hSmall : 16*(2*C)*l ≤ 1 := by nlinarith only [hProduct,hl.le,mul_nonneg hl.le hC]
  refine horizon_actual_corner_gap_common_gradient_angle d (fderiv ℝ d) 0 (R/2) (2*C) l
    (half_pos hR) hD h₀ (by positivity) hl hShort hSmall ?_
  intro x hx hPos w hw t ht hIn
  have hX : ‖x‖ < R/2 := mem_ball_zero_iff.mp hx
  have hBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : x+s • w ∈ ball (0:SpaceModel) R := by
    apply mem_ball_zero_iff.mpr
    have hNormSmall : ‖s • w‖ ≤ 2*l := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      calc
        s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hs.2.trans ht.2) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ ≤ 2*l := hw
    have hS := (norm_add_le x (s • w)).trans (add_le_add_right hNormSmall ‖x‖)
    linarith only [hS,hX,hLR,hR]
  have htW : t*‖w‖ ≤ 2*l := by
    calc
      t*‖w‖ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
      _ ≤ 2*l := hw
  have hLen : 2*(1+C)*(t*‖w‖) ≤ 1 := by
    have hMain := mul_le_mul_of_nonneg_left htW (show 0 ≤ 2*(1+C) by positivity)
    nlinarith only [hMain,hProduct,hl.le,mul_nonneg hl.le hC]
  exact horizon_actual_corner_gap_taylor_from_local_hessian d x w C t hC ht.1 hPos
    (ball (0:SpaceModel) R) hSmooth hH hLen hBound hIn

end
end EMClassification
#print axioms EMClassification.horizon_corner_true_gap_nonzero_gradient_from_local_hessian
