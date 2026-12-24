import TOD2_WEDGE_EXIT_R2
import TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_LOCAL_HESSIAN

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Original forward cone with arbitrary strictly positive opening,
as needed when two limiting pairs have a small common cone. The
first-exit argument uses the exact positive Taylor lower bound. -/
theorem horizon_actual_corner_forward_local_ray_stays_positive
    (d : SpaceModel → ℝ) (x e : SpaceModel) (L θ C : ℝ)
    (hD : Continuous d) (h0 : 0 < d x) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hN : d x ≤ ‖fderiv ℝ d x‖)
    (hE : ‖e‖ = 1) (hDir : θ * ‖fderiv ℝ d x‖ ≤ fderiv ℝ d x e)
    (hShort : 2*(1+C)*L ≤ 1) (hAngle : 8*C*L ≤ θ)
    (B : Set SpaceModel) (hBox : ∀ t ∈ Icc (0:ℝ) L, x+t • e ∈ B)
    (hSmooth : ∀ y ∈ B, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ B, 0 < d y → ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖)) :
    ∀ t ∈ Icc (0:ℝ) L, 0 < d (x+t • e) := by
  let f : ℝ → ℝ := fun t => d (x+t • e)
  have hf : Continuous f := hD.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hf₀ : 0 < f 0 := by simpa only [f,zero_smul,add_zero] using h0
  apply original_wedge_positive_first_exit f L (d x) h0 hf hf₀
  intro t ht hPrefix
  have hS : 2*(1+C)*(t*‖e‖) ≤ 1 := by
    rw [hE,mul_one]
    exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hShort
  have hP : 4*(2*C)*t ≤ θ := by
    calc
      _ ≤ 4*(2*C)*L := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 8*C*L := by ring
      _ ≤ θ := hAngle
  have hTaylor := horizon_actual_corner_gap_taylor_from_local_hessian d x e C t hC ht.1 h0 B hSmooth hH hS
    (fun u hu => hBox u ⟨hu.1,hu.2.trans ht.2⟩) hPrefix
  rw [hE,one_pow,mul_one] at hTaylor
  have hL := original_wedge_forward_cone_price (d x) ‖fderiv ℝ d x‖ (fderiv ℝ d x e)
    θ (2*C) t h0 hN hθ (by positivity) ht.1 hDir hP
  have hNeg := (abs_le.mp hTaylor).1
  change d x ≤ d (x+t • e)
  linarith only [hL,hNeg]

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_forward_local_ray_stays_positive
