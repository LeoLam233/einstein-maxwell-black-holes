import TOD6_OTHER_END_ACTUAL_ORIGINAL_AXIS_ROOT_SLOPE_R3
import Mathlib.Tactic.Positivity
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A lower bound for the original inward conormal in the fixed
axis and an upper bound for its planar slots yield a uniform slope.
No lower bound on the coordinate chart radius is used. -/
theorem other_end_actual_original_axis_root_has_uniform_slope
    (D : Y × ℝ → ℝ) (p : Y) (z a C : ℝ)
    (hD : D (p,z) = 0) (hc : ContDiffAt ℝ ∞ D (p,z))
    (ha : 0 < a) (hP : a ≤ fderiv ℝ D (p,z) (0,1))
    (hN : ∀ w : Y, |fderiv ℝ D (p,z) (w,0)| ≤ C * ‖w‖) :
    ∃ b : Y → ℝ, b p = z ∧ ContDiffAt ℝ ∞ b p ∧
      (∀ᶠ y in 𝓝 p, D (y,b y) = 0) ∧
      ∀ w : Y, |fderiv ℝ b p w| ≤ (C/a)*‖w‖ := by
  have hP' := ha.trans_le hP
  obtain ⟨b,hb,hBc,hEq,hSlope⟩ := other_end_actual_original_axis_root_has_same_slope
    D p z hD hc hP'
  refine ⟨b,hb,hBc,hEq,?_⟩
  intro w
  rw [hSlope,abs_div,abs_neg,abs_of_pos hP']
  calc
    _ ≤ |fderiv ℝ D (p,z) (w,0)| / a :=
      div_le_div_of_nonneg_left (abs_nonneg _) ha hP
    _ ≤ (C*‖w‖)/a := div_le_div_of_nonneg_right (hN w) ha.le
    _ = (C/a)*‖w‖ := mul_div_right_comm _ _ _

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_axis_root_has_uniform_slope


