import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GAP_LIMIT_NONZERO_R3
import Mathlib.Tactic.Linarith

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- The chosen common axis reads opposite signs on opposite
limiting gap gradients and can be chosen before shrinking the
actual side. -/
theorem horizon_corner_axis_signed_for_opposite_limits
    (P : SpaceModel →L[ℝ] ℝ) (hP : P ≠ 0) :
    ∃ e : SpaceModel, ‖e‖ = 1 ∧ 0 < P e ∧
      ∀ Q : SpaceModel →L[ℝ] ℝ, (∃ k > (0:ℝ), Q = -k • P) → Q e < 0 := by
  have hn : ∃ u : SpaceModel, P u ≠ 0 := by
    by_contra! h
    apply hP
    ext u
    exact h u
  obtain ⟨u,hu⟩ := hn
  have hPos : ∃ w : SpaceModel, 0 < P w := by
    rcases lt_or_gt_of_ne hu with h|h
    · exact ⟨-u,by rw [map_neg]; exact neg_pos.mpr h⟩
    · exact ⟨u,h⟩
  obtain ⟨w,hw⟩ := hPos
  have hw₀ : w ≠ 0 := by intro h; rw [h,map_zero] at hw; exact (lt_irrefl _ hw)
  have hnW := norm_pos_iff.mpr hw₀
  let e := ‖w‖⁻¹ • w
  have hE : 0 < P e := by
    dsimp only [e]
    rw [map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hnW) hw
  refine ⟨e,?_,hE,?_⟩
  · dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnW),inv_mul_cancel₀ hnW.ne']
  · rintro Q ⟨k,hk,rfl⟩
    simp only [smul_apply,smul_eq_mul]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hE

end
end EMClassification
#print axioms EMClassification.horizon_corner_axis_signed_for_opposite_limits
