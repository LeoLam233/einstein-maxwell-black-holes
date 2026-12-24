import TOD6_OTHER_END_ACTUAL_FIXED_OBLIQUE_MARGIN
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A single open cap chosen at the limiting field controls all true
inward high-pairing unit normals sufficiently far out. The variation
of the physical field U across endpoints does not vary the cap. -/
theorem other_end_actual_fixed_limit_axis_cap_retains_true_inward_pressure
    (h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (U Ulim e : X)
    (a b C : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (ν : Set X) (hF : ∀ n ∈ ν, a ≤ h U n)
    (hOp : ∀ w, ∀ n ∈ ν, |h w n| ≤ C*‖w‖)
    (hU : ‖U-Ulim‖ ≤ a/(4*C)) (hE : e ∈ ball (b • Ulim) (b*a/(4*C))) :
    ∀ n ∈ ν, b*a/2 ≤ h e n := by
  apply other_end_fixed_oblique_projection_margin_from_same_pairing h U e b C a hb ν hF hOp
  have hE' : ‖e-b • Ulim‖ ≤ b*a/(4*C) := by
    have h := Metric.mem_ball.mp hE
    rw [dist_eq_norm] at h
    exact h.le
  have hEq : e-b • U = (e-b • Ulim) + b • (Ulim-U) := by
    rw [smul_sub]
    abel
  have hV : ‖b • (Ulim-U)‖ ≤ b*(a/(4*C)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,norm_sub_rev Ulim U]
    exact mul_le_mul_of_nonneg_left hU hb.le
  have hTot : ‖e-b • U‖ ≤ b*a/(4*C) + b*(a/(4*C)) := by
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add hE' hV)
  calc
    _ ≤ C*(b*a/(4*C) + b*(a/(4*C))) := mul_le_mul_of_nonneg_left hTot hC.le
    _ = _ := by field_simp [hC.ne']; ring

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_limit_axis_cap_retains_true_inward_pressure

