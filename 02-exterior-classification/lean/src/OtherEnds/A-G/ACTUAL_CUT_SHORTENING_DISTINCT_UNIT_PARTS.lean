import GEODESIC_ACTUAL_CORNER_COVECTORS
import Mathlib.Analysis.InnerProductSpace.Basic
namespace EMClassification

/-- In an adapted unit normal frame of a strictly spacelike sweep,
distinct normalized future null directions can be shortened on both
sides by a tangent variation staying inside that sweep: use b−a. -/
theorem other_end_distinct_unit_spatial_null_parts_give_cut_shortening
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    ∃ w : V, inner ℝ a w < 0 ∧ 0 < inner ℝ b w := by
  have hh : (0:ℝ) < ‖a-b‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have hab : inner ℝ a b = inner ℝ b a := (real_inner_comm b a)
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq,hb]; norm_num
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,haa,hbb,hab] at hh
  refine ⟨b-a,?_,?_⟩
  · rw [inner_sub_right,haa,hab]
    linarith
  · rw [inner_sub_right,hbb]
    linarith

end EMClassification
#print axioms EMClassification.other_end_distinct_unit_spatial_null_parts_give_cut_shortening