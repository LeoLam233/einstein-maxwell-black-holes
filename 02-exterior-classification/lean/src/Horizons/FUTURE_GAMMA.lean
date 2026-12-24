import TOD6_HORIZON_LORENTZ_GRAM_FOUR_R2

open Set Filter Function
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Direct proof of the future boost coefficient bound using the
positive screen and the signed time axis. -/
theorem horizon_future_gamma_ge_one
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ a b, B a b = B b a)
    (T v : E) (hT : B T T = -1) (hv : B v v = -1)
    (hF : B T v < 0)
    (hSpatial : ∀ w, B T w = 0 → 0 ≤ B w w) :
    1 ≤ -B T v := by
  let γ := -B T v
  let u := v-γ • T
  have hZ : B T u = 0 := by
    simp only [u,map_sub,map_smul,smul_eq_mul,hT]
    dsimp [γ]
    ring
  have hP := hSpatial u hZ
  have hU : B u u = γ^2-1 := by
    simp only [u,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hT,hv,hSym v T]
    dsimp [γ]
    ring
  rw [hU] at hP
  have hγ : 0 < γ := neg_pos.mpr hF
  by_contra hh
  have hLt : γ < 1 := lt_of_not_ge hh
  have hNeg := mul_neg_of_neg_of_pos (sub_neg.mpr hLt) (show 0 < γ+1 by linarith)
  nlinarith only [hNeg,hP]

end
end EMClassification
#print axioms EMClassification.horizon_future_gamma_ge_one

