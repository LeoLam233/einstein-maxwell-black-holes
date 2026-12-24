import TOD6_HORIZON_ACTUAL_CORNER_SAME_POS_LABEL_EXACT_EDGE

open Set Metric
namespace EMClassification
noncomputable section

/-- The transverse Lipschitz budget of the original gap chooses one
smaller disk before all actual original edge heights are defined. -/
theorem horizon_corner_uniform_original_lower_buffer
    {E : Type*} [NormedAddCommGroup E] (d : E → ℝ)
    (κ a η L : ℝ) (hκ : 0 < κ) (ha : 0 < a) (hη : 0 < η) (hL : 0 ≤ L)
    (hAt : d 0 = 0)
    (hLip : ∀ y : E, ‖y‖ ≤ η → |d y-d 0| ≤ L*‖y‖) :
    ∃ ε > (0:ℝ), ε ≤ η ∧ ∀ y : E, ‖y‖ ≤ ε → d y < κ*a := by
  let ε := min η (κ*a/(2*(L+1)))
  have hDen : 0 < 2*(L+1) := by positivity
  have hε : 0 < ε := lt_min hη (div_pos (mul_pos hκ ha) hDen)
  refine ⟨ε,hε,min_le_left ..,?_⟩
  intro y hy
  have hdy := hLip y (hy.trans (min_le_left .. : ε ≤ η))
  rw [hAt,sub_zero] at hdy
  have hy' : ‖y‖ ≤ κ*a/(2*(L+1)) := hy.trans (min_le_right ..)
  have hY := (le_div_iff₀ hDen).mp hy'
  have h₀ : d y ≤ L*‖y‖ := (le_abs_self _).trans hdy
  nlinarith only [hY,h₀,norm_nonneg y,mul_pos hκ ha]

end
end EMClassification
#print axioms EMClassification.horizon_corner_uniform_original_lower_buffer
