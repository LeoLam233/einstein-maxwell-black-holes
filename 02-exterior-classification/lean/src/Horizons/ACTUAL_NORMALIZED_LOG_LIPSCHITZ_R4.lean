import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp

open Set Filter Function Metric
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a genuine time cell separated from its launch point,
the positive logarithmic clock has a compact lower bound. The
normalized physical log inherits a Lipschitz estimate from it. -/
theorem horizon_actual_normalized_log_lipschitz
    (u : ℝ → E) (S : Set ℝ) (L : E →L[ℝ] ℝ)
    (K : NNReal) (hU : LipschitzOnWith K u S)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hclk : ∀ t ∈ S, m ≤ L (u t))
    (hbound : ∀ t ∈ S, ‖u t‖ ≤ M) :
    ∃ N : NNReal, LipschitzOnWith N (fun t => (L (u t))⁻¹ • u t) S := by
  let C := (m⁻¹ + (M * ‖L‖) / m^2) * (K:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C,hC⟩,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)⟩
  let a := L (u x)
  let b := L (u y)
  have ha : 0 < a := hm.trans_le (hclk x hx)
  have hb : 0 < b := hm.trans_le (hclk y hy)
  have hAB : m^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul (hclk x hx) (hclk y hy) hm.le ha.le
  have hA : a⁻¹ ≤ m⁻¹ := (inv_le_inv₀ ha hm).mpr (hclk x hx)
  have hL : |b-a| ≤ ‖L‖ * ‖u x-u y‖ := by
    rw [abs_sub_comm,← Real.norm_eq_abs,← map_sub]
    exact L.le_opNorm _
  have hi : |a⁻¹-b⁻¹| ≤ ‖L‖*‖u x-u y‖ / m^2 := by
    have he : a⁻¹-b⁻¹ = (b-a)/(a*b) := by field_simp
    rw [he,abs_div,abs_of_pos (mul_pos ha hb)]
    exact (div_le_div_of_nonneg_right hL (mul_pos ha hb).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_pos_of_pos hm) hAB)
  have hv : a⁻¹ • u x - b⁻¹ • u y = a⁻¹ • (u x-u y) + (a⁻¹-b⁻¹) • u y := by
    rw [smul_sub,sub_smul]
    abel
  change dist (a⁻¹ • u x) (b⁻¹ • u y) ≤ C * dist x y
  rw [dist_eq_norm,hv]
  calc
    ‖a⁻¹ • (u x - u y) + (a⁻¹ - b⁻¹) • u y‖
        ≤ ‖a⁻¹ • (u x - u y)‖ + ‖(a⁻¹ - b⁻¹) • u y‖ := norm_add_le _ _
    _ ≤ m⁻¹ * ‖u x-u y‖ + (‖L‖*‖u x-u y‖/m^2) * M := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      exact add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (mul_le_mul hi (hbound y hy) (norm_nonneg _) (by positivity))
    _ = (m⁻¹ + (M * ‖L‖) / m^2) * ‖u x-u y‖ := by ring
    _ ≤ C * dist x y := by
      rw [show C * dist x y = (m⁻¹ + (M * ‖L‖) / m^2) * ((K:ℝ) * dist x y) from mul_assoc _ _ _]
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hU.dist_le_mul x hx y hy)
        (by positivity)

end
end EMClassification
#print axioms EMClassification.horizon_actual_normalized_log_lipschitz
