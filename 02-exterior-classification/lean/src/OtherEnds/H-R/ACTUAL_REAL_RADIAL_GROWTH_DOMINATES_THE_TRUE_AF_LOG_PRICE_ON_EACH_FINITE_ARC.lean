import TOD6_OTHER_END_ACTUAL_COALESCING_ESCAPE_WEIGHT
open Set Filter
namespace EMClassification
noncomputable section

/-- Pointwise comparison of the physical AF price along a particular
growing finite arc, before any integration or choice of endpoints. -/
theorem other_end_actual_true_radial_square_growth_dominates_every_finite_time_AF_log_price
    (R u t α : ℝ) (hR : 0<R) (hU : 0≤u) (hα : 0<α)
    (h : R^2+t^2/2≤u^2) :
    u^(-1-α)≤(R^2+t^2/2)^(-(1+α)/2) := by
  have hX : 0<R^2+t^2/2 := by positivity
  have hS : Real.sqrt (R^2+t^2/2)≤u := (Real.sqrt_le_iff.mpr ⟨hU,h⟩)
  calc
    u^(-1-α) ≤ Real.sqrt (R^2+t^2/2)^(-1-α) :=
      Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hX) hS (by linarith)
    _ = (R^2+t^2/2)^(-(1+α)/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hX.le]
      congr 1
      ring

end
end EMClassification
#print axioms EMClassification.other_end_actual_true_radial_square_growth_dominates_every_finite_time_AF_log_price
