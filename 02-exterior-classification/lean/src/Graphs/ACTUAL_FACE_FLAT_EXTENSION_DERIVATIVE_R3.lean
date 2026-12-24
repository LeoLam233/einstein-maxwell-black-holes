import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_DERIVATIVE_R2

/-! The analytic extension step for a flat angular blend.
The true first derivative onAxis the normal axis is zero by the
quadratic pointwise remainder, regardless of the angle
along which the point approaches the face. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Asymptotics
open scoped Topology ContDiff
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actualGraph_quadratic_flat_has_zero_fderiv
    (f : E→F) (x : E) (C : ℝ) (C₀ : 0≤C) (fx : f x=0)
    (H : ∀ᶠ y in 𝓝 x,‖f y‖≤C*‖y-x‖^2) :
    HasFDerivAt f (0:E→L[ℝ]F) x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply isLittleO_iff.mpr
  intro ε hε
  have hC : 0<C+1 := by linarith only [C₀]
  have δ : 0<ε/(C+1) := div_pos hε hC
  filter_upwards [H,ball_mem_nhds x δ] with y hy hd
  have r : ‖y-x‖≤ε/(C+1) := by
    have T := (mem_ball.mp hd).le
    simpa only [dist_eq_norm] using T
  have t : C*‖y-x‖≤ε := by
    have B := (le_div_iff₀ hC).mp r
    nlinarith only [B,norm_nonneg (y-x)]
  change ‖f y-f x-(0:E→L[ℝ]F) (y-x)‖≤ε*‖y-x‖
  rw [fx,sub_zero,zero_apply,sub_zero]
  exact hy.trans ((show C*‖y-x‖^2=(C*‖y-x‖)*‖y-x‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right t (norm_nonneg _)))

theorem actualGraph_axis_extension_uses_same_derivative
    (U Z : Set E) (u : IsOpen U) (f : E→F) (A : E→E→L[ℝ]F) (n : WithTop ENat) (hn : n≠ω)
    (c : ContDiffOn ℝ n A U)
    (off : ∀ x∈U,x∉Z→HasFDerivAt f (A x) x)
    (onAxis : ∀ x∈U,x∈Z→f x=0 ∧ A x=0 ∧
      ∃ C≥0,∀ᶠ y in 𝓝 x,‖f y‖≤C*‖y-x‖^2) :
    ContDiffOn ℝ (n+1) f U := by
  have d (x : E) (hx : x∈U) : HasFDerivAt f (A x) x := by
    by_cases H : x∈Z
    · obtain ⟨F₀,A₀,C,C₀,B⟩ := onAxis x hx H
      rw [A₀]
      exact actualGraph_quadratic_flat_has_zero_fderiv f x C C₀ F₀ B
    · exact off x hx H
  apply (contDiffOn_succ_iff_fderiv_of_isOpen u).mpr
  have t : ContDiffOn ℝ n (fderiv ℝ f) U := c.congr (fun x hx=>(d x hx).fderiv)
  exact ⟨fun x hx=>(d x hx).differentiableAt.differentiableWithinAt,fun h=>(hn h).elim,t⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_quadratic_flat_has_zero_fderiv
#print axioms EMClassification.Tod4.actualGraph_axis_extension_uses_same_derivative
