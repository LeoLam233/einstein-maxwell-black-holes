import TOD6_OTHER_END_ACTUAL_ONE_ACTIVE_SIGNED_GERM_SAME_RAY
open Set Filter
namespace EMClassification
noncomputable section

/-- Two cooriented cut covectors with one common inward test either
have exact two-dimensional dual tests, or lie on the same positive
ray. Distinct ambient light lines need not give distinct cut rays. -/
theorem other_end_actual_two_cut_rows_dual_or_same_positive_ray
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B : V →ₗ[ℝ] ℝ) (e : V) (hA : 0 < A e) (hB : 0 < B e) :
    (∃ u w, A u = 1 ∧ B u = 0 ∧ A w = 0 ∧ B w = 1) ∨
    (∃ c : ℝ, 0 < c ∧ ∀ v, B v = c*A v) := by
  let u := (A e)⁻¹ • e
  have hu : A u = 1 := by rw [show u = (A e)⁻¹ • e from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hA.ne']
  by_cases h : ∃ z, A z = 0 ∧ B z ≠ 0
  · obtain ⟨z,hz,hzn⟩ := h
    let w := (B z)⁻¹ • z
    have hAw : A w = 0 := by rw [show w = (B z)⁻¹ • z from rfl,map_smul,smul_eq_mul,hz,mul_zero]
    have hBw : B w = 1 := by rw [show w = (B z)⁻¹ • z from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hzn]
    refine Or.inl ⟨u-B u • w,w,?_,?_,hAw,hBw⟩
    · simp only [map_sub,map_smul,smul_eq_mul,hu,hAw,mul_zero,sub_zero]
    · simp only [map_sub,map_smul,smul_eq_mul,hBw,mul_one,sub_self]
  · have hK (z : V) (hz : A z = 0) : B z = 0 := by
      by_contra hn
      exact h ⟨z,hz,hn⟩
    have hFormula (v : V) : B v = (B u)*A v := by
      have hZ := hK (v-A v • u) (by rw [map_sub,map_smul,smul_eq_mul,hu,mul_one,sub_self])
      rw [map_sub,map_smul,smul_eq_mul,mul_comm (A v) (B u)] at hZ
      exact sub_eq_zero.mp hZ
    refine Or.inr ⟨B u,?_,hFormula⟩
    rw [show u = (A e)⁻¹ • e from rfl,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hA) hB

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_cut_rows_dual_or_same_positive_ray
