import TOD6_OTHER_END_ACTUAL_CUT_SHORTENING_DISTINCT_UNIT_PARTS
namespace EMClassification

/-- Once the actual spacelike cut has been put in an adapted frame,
each future-null tangent is determined by its positive normal
speed and its normalized spatial projection. The open-patch
first variation therefore suffices for exact affine matching. -/
theorem other_end_actual_spacelike_patch_no_shortening_aligns_null_tangents
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ w : V, u * inner ℝ a w < 0 → ¬ 0 < v * inner ℝ b w) :
    (v,v • b) = (v/u) • ((u,u • a) : ℝ × V) := by
  have hEq : a = b := by
    by_contra hn
    obtain ⟨w,hw,hw'⟩ := other_end_distinct_unit_spatial_null_parts_give_cut_shortening a b ha hb hn
    exact h w (mul_neg_of_pos_of_neg hu hw) (mul_pos hv hw')
  have hc : (v/u)*u = v := div_mul_cancel₀ _ hu.ne'
  apply Prod.ext
  · change v = (v/u)*u
    exact hc.symm
  · change v • b = (v/u) • (u • a)
    rw [smul_smul,hc,hEq]

end EMClassification
#print axioms EMClassification.other_end_actual_spacelike_patch_no_shortening_aligns_null_tangents