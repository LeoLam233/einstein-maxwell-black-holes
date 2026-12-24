import TOD6_HORIZON_ACTUAL_CORNER_UNIFORM_OPENING_ENDPOINTS
import Mathlib.Tactic.Linarith

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- Every point on a sufficiently narrow original transverse disk
belongs to one fixed dual aperture. The constants are independent
of the direction chosen inside the top disk. -/
theorem horizon_corner_true_top_disk_in_fixed_dual_aperture
    (P : SpaceModel →L[ℝ] ℝ) (axis : SpaceModel) (hN : ‖axis‖ = 1)
    (hP : 0 < P axis) :
    ∃ η > (0:ℝ), ∀ (a : ℝ) (_ : 0 < a) (y : SpaceModel), ‖y‖ ≤ η*a →
      let z := a • axis+y
      let r := ‖z‖
      let e := r⁻¹ • z
      0 < r ∧ r ≤ 2*a ∧ ‖e‖ = 1 ∧ (P axis)/4 ≤ P e ∧ r • e = z := by
  let η := min (1/2:ℝ) (P axis/(4*(‖P‖+1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hP (by positivity))
  refine ⟨η,hη,?_⟩
  intro a ha y hy
  dsimp only
  let z := a • axis+y
  let r := ‖z‖
  let e := r⁻¹ • z
  have hη₁ : η ≤ 1/2 := min_le_left _ _
  have hη₂ : η ≤ P axis/(4*(‖P‖+1)) := min_le_right _ _
  have hη₃ : ‖P‖*η ≤ P axis/4 := by
    have hTmp := (le_div_iff₀ (show 0 < 4*(‖P‖+1) by positivity)).mp hη₂
    nlinarith only [hTmp,hη.le]
  have hEy : |P y| ≤ (P axis/4)*a := by
    rw [← Real.norm_eq_abs]
    calc
      ‖P y‖ ≤ ‖P‖ * ‖y‖ := P.le_opNorm y
      _ ≤ ‖P‖*(η*a) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = (‖P‖*η)*a := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hη₃ ha.le
  have hZ : 0 < P z := by
    have hLow := (abs_le.mp hEy).1
    simp only [z,map_add,map_smul,smul_eq_mul]
    nlinarith only [hLow,mul_pos hP ha]
  have hZ₀ : z ≠ 0 := by intro h; rw [h,map_zero] at hZ; exact (lt_irrefl _ hZ)
  have hr : 0 < r := norm_pos_iff.mpr hZ₀
  have hr₂ : r ≤ 2*a := by
    have hB := norm_add_le (a • axis) y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,hN,mul_one] at hB
    change ‖a • axis+y‖ ≤ 2*a
    have hB₂ : η*a ≤ a/2 := by linarith only [mul_le_mul_of_nonneg_right hη₁ ha.le]
    have hh : ‖a • axis+y‖ ≤ a+a/2 := hB.trans (add_le_add_right (hy.trans hB₂) a)
    linarith only [hh,ha]
  have hUnit : ‖e‖ = 1 := by
    rw [show e = r⁻¹ • z by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hEval : P axis/4 ≤ P e := by
    rw [show e = r⁻¹ • z by rfl,map_smul,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hr]
    have hLow := (abs_le.mp hEy).1
    have hB := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ P axis/4 by positivity)
    simp only [z,map_add,map_smul,smul_eq_mul]
    nlinarith only [hLow,hB,mul_pos hP ha]
  refine ⟨hr,hr₂,hUnit,hEval,?_⟩
  change r • (r⁻¹ • z) = z
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

end
end EMClassification
#print axioms EMClassification.horizon_corner_true_top_disk_in_fixed_dual_aperture
