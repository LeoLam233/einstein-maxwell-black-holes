import TOD6_HORIZON_ACTUAL_FIXED_AUX_TEMPORAL_MARGIN
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Function
namespace EMClassification
noncomputable section

/-- The physical auxiliary-unit equation turns the same affine
radial parameter speed into the reciprocal of its original
auxiliary arclength density, with the sign fixed by the ray. -/
theorem horizon_actual_aux_unit_affine_speed_exact
    (B : ChartBilinear) (v : SpaceTimeModel) (d : ℝ)
    (hd : 0 < d) (hUnit : B (d • v) (d • v) = 1) :
    0 < B v v ∧ d * Real.sqrt (B v v) = 1 := by
  have hEq : d^2 * B v v = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul] at hUnit
    nlinarith only [hUnit]
  have hPos : 0 < B v v := by
    by_contra! hn
    exact (not_le_of_gt zero_lt_one) (hEq ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hn)
  have hSq : (d * Real.sqrt (B v v))^2 = 1 := by
    rw [mul_pow,Real.sq_sqrt hPos.le,hEq]
  exact ⟨hPos,by nlinarith only [hSq,mul_pos hd (Real.sqrt_pos.mpr hPos)]⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_aux_unit_affine_speed_exact
