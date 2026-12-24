import TOD6_OTHER_END_ACTUAL_ESCAPE_LOG_GAP_BUDGET_R2
open Set Filter Function
namespace EMClassification
noncomputable section

/-- Forward arclength points outward once the actual Cartesian squared
radius satisfies the uniform acceleration estimate. -/
theorem other_end_actual_squared_radius_stays_in_open_tail
    (u : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hU : ContinuousOn u (Icc 0 b)) (hD : ContinuousOn (deriv u) (Icc 0 b))
    (hU' : ∀ t ∈ Ioo 0 b, DifferentiableAt ℝ u t)
    (hD' : ∀ t ∈ Ioo 0 b, DifferentiableAt ℝ (deriv u) t)
    (hZero : 0 ≤ deriv u 0)
    (hAccel : ∀ t ∈ Ioo 0 b, 1 ≤ deriv (deriv u) t) :
    ∀ t ∈ Icc 0 b, u 0 + t^2/2 ≤ u t := by
  let w := fun t => deriv u t - t
  have hW : MonotoneOn w (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hD.sub continuousOn_id)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hD' t ht).sub differentiableAt_id).differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have h := ((hD' t ht).hasDerivAt.sub (hasDerivAt_id t)).deriv
    change 0 ≤ deriv (deriv u - id) t
    rw [h]
    exact sub_nonneg.mpr (hAccel t ht)
  have hVel (t : ℝ) (ht : t ∈ Icc 0 b) : t ≤ deriv u t := by
    have h := hW (left_mem_Icc.mpr hb) ht ht.1
    dsimp [w] at h
    linarith
  let F := fun t => u t - t^2/2
  have hF : MonotoneOn F (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hU.sub ((continuous_id.pow 2).div_const _).continuousOn)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hU' t ht).sub ((differentiableAt_id.pow 2).div_const 2)).differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have h := ((hU' t ht).hasDerivAt.sub (((hasDerivAt_id t).pow 2).div_const 2)).deriv
    change 0 ≤ deriv (u - fun x : ℝ => (id ^ 2) x / 2) t
    rw [h]
    have hv := hVel t ⟨ht.1.le,ht.2.le⟩
    norm_num [id]
    linarith
  intro t ht
  have h := hF (left_mem_Icc.mpr hb) ht ht.1
  dsimp [F] at h
  linarith

end
end EMClassification
#print axioms EMClassification.other_end_actual_squared_radius_stays_in_open_tail

