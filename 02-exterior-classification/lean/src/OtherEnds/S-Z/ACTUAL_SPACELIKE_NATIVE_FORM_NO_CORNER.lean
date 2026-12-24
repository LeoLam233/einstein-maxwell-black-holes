import TOD6_OTHER_END_ACTUAL_ADAPTED_PATCH_NO_CORNER
import Mathlib.Tactic.Linarith
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A genuine spacelike bilinear form suffices for the signed
first-variation witness. No orthonormal coordinate rechart of its
physical positive definite tangent space is needed. -/
theorem other_end_actual_spacelike_form_distinct_normalized_parts_shortens_both
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x ≠ 0, 0 < B x x)
    (a b : E) (ha : B a a = 1) (hb : B b b = 1) (hne : a ≠ b) :
    B a (b-a) < 0 ∧ 0 < B b (b-a) := by
  have hp := hPos (a-b) (sub_ne_zero.mpr hne)
  simp only [map_sub,LinearMap.sub_apply,ha,hb,hSym b a] at hp
  rw [map_sub,ha,map_sub,hb,hSym b a]
  constructor <;> linarith only [hp]

/-- In a fixed (not necessarily orthonormal) spacelike written
tangent, failure of the actual double endpoint shortening aligns
both future-null vectors with their exact positive affine ratio. -/
theorem other_end_actual_spacelike_form_no_double_shortening_aligns
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x ≠ 0, 0 < B x x)
    (a b : E) (ha : B a a = 1) (hb : B b b = 1)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hNo : ∀ w, u * B a w < 0 → ¬ 0 < v * B b w) :
    (v,v • b) = (v/u) • ((u,u • a) : ℝ × E) := by
  have hEq : a = b := by
    by_contra hn
    have h := other_end_actual_spacelike_form_distinct_normalized_parts_shortens_both
      B hSym hPos a b ha hb hn
    exact hNo _ (mul_neg_of_pos_of_neg hu h.1) (mul_pos hv h.2)
  have hRatio : (v/u)*u = v := div_mul_cancel₀ _ hu.ne'
  apply Prod.ext
  · exact hRatio.symm
  · change v • b = (v/u) • (u • a)
    rw [smul_smul,hRatio,hEq]

end
end EMClassification
#print axioms EMClassification.other_end_actual_spacelike_form_distinct_normalized_parts_shortens_both
#print axioms EMClassification.other_end_actual_spacelike_form_no_double_shortening_aligns