import TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_HESSIAN_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Strict positivity in a limiting dual direction is uniform along
actual moving rays to the same comparison point. Its opening need not
be the fixed one-half aperture used for a single interior ball. -/
theorem horizon_corner_uniform_moving_cone_opening_of_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → E →L[ℝ] ℝ) (P : E →L[ℝ] ℝ) (e : E)
    (hP : Tendsto p atTop (𝓝 P))
    (hPos : 0 < P e) :
    ∃ θ > (0:ℝ), ∀ w : ℕ → E, Tendsto w atTop (𝓝 e) →
      ∀ᶠ j in atTop, θ*‖p j‖ ≤ p j (w j) := by
  let θ := P e / (2*(‖P‖+1))
  have hden : 0 < 2*(‖P‖+1) := by positivity
  have hθ : 0 < θ := div_pos hPos hden
  refine ⟨θ,hθ,?_⟩
  intro w hW
  have hEval : Tendsto (fun j => p j (w j)) atTop (𝓝 (P e)) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hP.prodMk_nhds hW)
  have hEval' : ∀ᶠ j in atTop, P e/2 < p j (w j) :=
    hEval.eventually (Ioi_mem_nhds (half_lt_self hPos))
  have hNorm : ∀ᶠ j in atTop, ‖p j‖ < ‖P‖+1 :=
    hP.norm.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  filter_upwards [hEval',hNorm] with n hv hn
  have h := mul_le_mul_of_nonneg_left hn.le hθ.le
  have hEq : θ*(‖P‖+1) = P e/2 := by
    dsimp [θ]
    field_simp [show ‖P‖+1 ≠ 0 by positivity]
  rw [hEq] at h
  exact h.trans hv.le

end
end EMClassification
#print axioms EMClassification.horizon_corner_uniform_moving_cone_opening_of_limit
