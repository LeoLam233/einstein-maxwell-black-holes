import TOD6_HORIZON_GENERATOR_RECIPROCAL_FINITE_TIME_R2

open Set
namespace EMClassification
noncomputable section

theorem horizon_generator_infinite_time_height_floor
    (u du : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b) (hC : 0 ≤ C)
    (hU : ∀ t ∈ Icc a b, 0 < u t)
    (hD : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (h : ∀ t ∈ Ioo a b, -C*(u t)^2 ≤ du t) :
    u a /(1+C*u a*(b-a)) ≤ u b := by
  let w := fun t : ℝ => C*(t-a)-(u t)⁻¹
  have hw (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt w
      (C-(-du t/(u t)^2)) t := by
    change HasDerivAt ((fun y => C*(y-a)) - u⁻¹) (C-(-du t/(u t)^2)) t
    simpa only [id_eq,sub_zero,one_mul,mul_one] using
      (((hasDerivAt_id t).sub_const a).const_mul C).sub ((hD t ht).inv (hU t ht).ne')
  have hc : ContinuousOn w (Icc a b) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn w (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hw t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htC := Ioo_subset_Icc_self ht
      rw [(hw t htC).deriv,sub_nonneg]
      apply (div_le_iff₀ (sq_pos_of_pos (hU t htC))).mpr
      linarith only [h t ht]
  have hx := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have ha := hU a (left_mem_Icc.mpr hab)
  have hb := hU b (right_mem_Icc.mpr hab)
  have hh : (u b)⁻¹ ≤ (u a)⁻¹+C*(b-a) := by
    dsimp [w] at hx
    linarith
  have hpos : 0 < 1+C*u a*(b-a) := by positivity
  have hR : (u a)⁻¹+C*(b-a) = (1+C*u a*(b-a))/u a := by
    field_simp
  rw [hR,← one_div] at hh
  apply (div_le_iff₀ hpos).mpr
  have hh' := (div_le_div_iff₀ hb ha).mp hh
  simpa only [one_mul,mul_comm,mul_one] using hh'

end
end EMClassification
#print axioms EMClassification.horizon_generator_infinite_time_height_floor
