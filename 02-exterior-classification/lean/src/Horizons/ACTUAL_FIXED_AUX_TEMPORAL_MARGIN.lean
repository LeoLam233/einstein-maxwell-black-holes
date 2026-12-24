import TOD6_HORIZON_ACTUAL_FIXED_TEMPORAL_COVECTOR_CONE_BUFFER

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A fixed chart covector margin for Euclidean unit directions
pays a uniform margin for the actual auxiliary-unit speed too.
The switch is by a bounded continuous bilinear form, not an
unjustified identification of the two unit conventions. -/
theorem horizon_actual_auxiliary_unit_temporal_margin
    (B A : ChartBilinear) (T v : SpaceTimeModel) (L : SpaceTimeModel →L[ℝ] ℝ)
    (m D : ℝ) (hm : 0 < m) (hD : 0 < D) (hAN : ‖A‖ ≤ D)
    (h : ∀ w : SpaceTimeModel, ‖w‖ = 1 → B w w ≤ 0 → B w T ≤ 0 → m ≤ L w)
    (hUnit : A v v = 1) (hV : B v v ≤ 0) (hVt : B v T ≤ 0) :
    m / Real.sqrt D ≤ L v := by
  have hv : v ≠ 0 := by
    intro hv
    simp [hv] at hUnit
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := (‖v‖)⁻¹ • v
  have hInv : 0 < (‖v‖)⁻¹ := inv_pos.mpr hnorm
  have hw : ‖w‖ = 1 := by
    rw [show w = (‖v‖)⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hInv,
      inv_mul_cancel₀ hnorm.ne']
  have hwB : B w w ≤ 0 := by
    change B ((‖v‖)⁻¹ • v) ((‖v‖)⁻¹ • v) ≤ 0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hInv.le (mul_nonpos_of_nonneg_of_nonpos hInv.le hV)
  have hwT : B w T ≤ 0 := by
    change B ((‖v‖)⁻¹ • v) T ≤ 0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hInv.le hVt
  have hBound : (1:ℝ) ≤ D * ‖v‖^2 := by
    have h1 := (A v).le_opNorm v
    have h2 := A.le_opNorm v
    rw [hUnit,Real.norm_eq_abs,abs_one] at h1
    calc
      1 ≤ ‖A v‖ * ‖v‖ := h1
      _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (D * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAN (norm_nonneg _)) (norm_nonneg _)
      _ = D * ‖v‖^2 := by ring
  have hS := Real.sqrt_pos.mpr hD
  have hProd : 1 ≤ Real.sqrt D * ‖v‖ := by
    have hS' : (1:ℝ)^2 ≤ (Real.sqrt D * ‖v‖)^2 := by
      rw [mul_pow,Real.sq_sqrt hD.le,one_pow]
      exact hBound
    nlinarith only [hS', mul_nonneg hS.le hnorm.le]
  have hL := h w hw hwB hwT
  change m ≤ L ((‖v‖)⁻¹ • v) at hL
  rw [map_smul,smul_eq_mul,inv_mul_eq_div] at hL
  calc
    m / Real.sqrt D ≤ m * ‖v‖ := by
      apply (div_le_iff₀ hS).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hProd hm.le]
    _ ≤ L v := (le_div_iff₀ hnorm).mp hL

end
end EMClassification
#print axioms EMClassification.horizon_actual_auxiliary_unit_temporal_margin
