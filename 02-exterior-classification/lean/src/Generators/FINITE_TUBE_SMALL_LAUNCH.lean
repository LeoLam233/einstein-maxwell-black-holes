import TOD6_HORIZON_GENERATOR_FINITE_SCREEN_DISPLACEMENT
import Mathlib.Tactic

open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_generator_choose_finite_tube_release_height
    (C T M c rₛ bₛ : ℝ) (hr : 0 < rₛ) (hb : 0 < bₛ) :
    ∃ r₀ > 0,
      C*r₀*T < 1/2 ∧ 2*M*r₀ < rₛ/2 ∧
        (T/c)*(r₀+4*C*r₀^2*T) < (bₛ/2)^2 := by
  let f := fun r : ℝ => C*r*T
  let g := fun r : ℝ => 2*M*r
  let h := fun r : ℝ => (T/c)*(r+4*C*r^2*T)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hf₀ : f 0 < 1/2 := by norm_num [f]
  have hg₀ : g 0 < rₛ/2 := by simpa [g] using (half_pos hr)
  have hh₀ : h 0 < (bₛ/2)^2 := by simpa [h] using (sq_pos_of_pos (half_pos hb))
  have hNear : {r : ℝ | f r < 1/2 ∧ g r < rₛ/2 ∧ h r < (bₛ/2)^2} ∈ 𝓝 (0:ℝ) :=
    (((isOpen_lt hf continuous_const).inter ((isOpen_lt hg continuous_const).inter
      (isOpen_lt hh continuous_const))).mem_nhds ⟨hf₀,hg₀,hh₀⟩)
  obtain ⟨ε,hε,hE⟩ := Metric.nhds_basis_ball.mem_iff.mp hNear
  have hm : ε/2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    linarith
  exact ⟨ε/2,half_pos hε,hE hm⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_choose_finite_tube_release_height
