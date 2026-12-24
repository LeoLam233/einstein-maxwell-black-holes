import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
open Set

namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Original two horizon constraints admit one truly inward
spatial direction: the difference of the adapted future null
directions. The strict margin uses that they are physically distinct. -/
theorem other_end_two_actual_unit_normals_common_inward
    (v w : Y) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hne : v ≠ w) :
    0 < inner ℝ (v-w) v ∧ 0 < inner ℝ (v-w) (-w) := by
  have hpos : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq,hw]; norm_num
  have hsq : 0 < ‖v-w‖^2 := sq_pos_of_pos hpos
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    hvv,hww,real_inner_comm w v] at hsq
  constructor
  · rw [inner_sub_left,hvv]
    linarith
  · rw [inner_neg_right,inner_sub_left,hww,real_inner_comm w v]
    linarith

end
end EMClassification
#print axioms EMClassification.other_end_two_actual_unit_normals_common_inward