import TOD6_ACTUAL_EXP_UNIFORM_RADIUS

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common open parameter box for the actual exponential
tube, including all compressed inverse longitudinal directions.
The enclosing velocity radius is from the original IVP. -/
theorem horizon_uniform_exp_velocity_box
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ δ > 0, ∀ (K U V : E) (k a b c : ℝ),
      ‖K‖ ≤ C → ‖U‖ ≤ C → ‖V‖ ≤ C → |c| ≤ 1 →
      |k| < δ → |a| < δ → |b| < δ →
      ‖(c*k) • K + a • U + b • V‖ < r := by
  let δ := r/(4*(1+C))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro K U V k a b c hK hU hV hc hk ha hb
  have h1 : |c*k| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul hc hk.le (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
  have hB : ‖(c*k) • K + a • U + b • V‖ ≤ 3*δ*C := by
    have hTri := (norm_add_le ((c*k) • K + a • U) (b • V)).trans
      (add_le_add_left (norm_add_le ((c*k) • K) (a • U)) _)
    simp only [norm_smul,Real.norm_eq_abs] at hTri
    have H1 := mul_le_mul h1 hK (norm_nonneg _) hδ.le
    have H2 := mul_le_mul ha.le hU (norm_nonneg _) hδ.le
    have H3 := mul_le_mul hb.le hV (norm_nonneg _) hδ.le
    linarith only [hTri,H1,H2,H3]
  apply hB.trans_lt
  dsimp [δ]
  have hden : 0 < 4*(1+C) := by positivity
  calc
    _ = (3*r*C)/(4*(1+C)) := by ring
    _ < r := (div_lt_iff₀ hden).2 (by nlinarith only [hr,mul_nonneg hr.le hC])

end
end EMClassification
#print axioms EMClassification.horizon_uniform_exp_velocity_box

