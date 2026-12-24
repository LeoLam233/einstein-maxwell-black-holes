import TOD4_SCHAUDER_ACTUAL_ONE_RADIUS

/-! One common relative scale for all centers in the original
buffered ball. It fixes both Newton contractions and the
physical inclusion of the normalized radius-two chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_choose_one_uniform_relative_scale
    (α D E M : ℝ) (hα : 0<α) (D₀ : 0≤D) (E₀ : 0≤E) (M₀ : 0≤M) :
    ∃ ε>0,∀ d : ℝ,0<d→d≤1→
      let r := ε*d
      0<r ∧ r≤1 ∧ 2*r*M<d/2 ∧
      18*D*(E*r^α)≤1/2 ∧ 9*(E*r^α)^2<1 := by
  obtain ⟨ε,ε₀,ε₁,buf,t₁,t₂⟩ := actualGraph_choose_one_Schauder_radius
    α (2*D) E (1/2) M hα (mul_nonneg (by norm_num) D₀) E₀ (by norm_num) M₀
  refine ⟨ε,ε₀,?_⟩
  intro d d₀ d₁ r
  have r₀ : 0<r := mul_pos ε₀ d₀
  have rt : r≤ε := mul_le_of_le_one_right ε₀.le d₁
  have b : 2*r*M<d/2 := by
    have C := mul_lt_mul_of_pos_right buf d₀
    dsimp only [r]
    nlinarith only [C]
  have scale : E*r^α≤E*ε^α := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow r₀.le rt hα.le) E₀
  have price : 18*D*(E*r^α)≤18*D*(E*ε^α) :=
    mul_le_mul_of_nonneg_left scale (mul_nonneg (by norm_num) D₀)
  have e₀ : 0≤E*r^α := mul_nonneg E₀ (Real.rpow_nonneg r₀.le _)
  have price₂ : 9*(E*r^α)^2≤9*(E*ε^α)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e₀ scale 2) (by norm_num)
  exact ⟨r₀,rt.trans ε₁,b,price.trans (by linarith only [t₁]),price₂.trans_lt t₂⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_choose_one_uniform_relative_scale
