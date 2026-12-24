import TOD6_HORIZON_NULL_PAIR_NORMALIZED

namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The unscaled longitudinal parameter is null and has the exact
three-dimensional screen Gram. Its time pairing −1 preserves the
nonzero physical direction in every limit. -/
theorem horizon_null_parameter_screen_gram
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSym : ∀ x y, B x y = B y x) (T m U V : E)
    (hT : B T T = -1) (hM : B m m = 1) (hTM : B T m = 0)
    (hTU : B T U = 0) (hTV : B T V = 0) (hMU : B m U = 0) (hMV : B m V = 0)
    (hU : B U U = 1) (hV : B V V = 1) (hUV : B U V = 0) :
    let K := T+m
    B K K = 0 ∧ B K U = 0 ∧ B K V = 0 ∧
      B U U = 1 ∧ B V V = 1 ∧ B U V = 0 ∧ B T K = -1 := by
  have hMT := (hSym m T).trans hTM
  simp only [map_add,LinearMap.add_apply,hT,hM,hTM,hMT,hTU,hTV,hMU,hMV,hU,hV,hUV,
    add_zero,zero_add,neg_add_cancel, and_self]

end
end EMClassification
#print axioms EMClassification.horizon_null_parameter_screen_gram

