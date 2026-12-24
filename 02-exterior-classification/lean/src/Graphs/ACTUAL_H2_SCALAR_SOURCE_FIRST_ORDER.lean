import TOD4_GRAPH_H2_DIFFERENCE_QUOTIENT_ENERGY_R3
import TOD4_GRAPH_L2_VARIABLE_COEFFICIENT_R3

/-! C30R Appendix H² source pairing: transferring the actual
difference from the scalar forcing onto the test incurs only its
first directional derivative. The scalar source is merely L². -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped ContDiff
noncomputable section

theorem graphActualRealL2_square (f : SpaceModel→ℝ) (h : MemLp f 2 volume) :
    ‖h.toLp f‖^2=∫ x,f x^2 := by
  let F := h.toLp f
  change ‖F‖^2=_
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp h] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem actualGraphWeakScalarSource_transferred_price
    (g ψ : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (hh : h≠0)
    (hψ : ContDiff ℝ (1+1) ψ) (hG : MemLp g 2 volume)
    (hΔ : MemLp (actualGraphDifferenceQuotient ψ e h) 2 volume)
    (hJoint : Integrable (fun p : SpaceModel×ℝ => (actualGraphSlopeAlong ψ e h p.1 p.2)^2)
      (volume.prod graphUnitIntervalMeasure)) :
    |∫ x,g x*actualGraphDifferenceQuotient ψ e h x| ≤
      Real.sqrt (∫ x,g x^2)*Real.sqrt (∫ x,(fderiv ℝ ψ x e)^2) := by
  let G := hG.toLp g
  let W := hΔ.toLp (actualGraphDifferenceQuotient ψ e h)
  have hI : inner ℝ G W = ∫ x,g x*actualGraphDifferenceQuotient ψ e h x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hG,MemLp.coeFn_toLp hΔ] with x hg hδ
    rw [hg,hδ,Real.inner_apply,mul_comm]
  have hg : ‖G‖ = Real.sqrt (∫ x,g x^2) := by
    rw [←graphActualRealL2_square g hG,Real.sqrt_sq (norm_nonneg _)]
  have hw : ‖W‖ ≤ Real.sqrt (∫ x,(fderiv ℝ ψ x e)^2) := by
    have h := Real.sqrt_le_sqrt (actualGraphDifferenceQuotient_L2_charge ψ e h hh hψ hJoint)
    rw [←graphActualRealL2_square _ hΔ,Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  rw [←hI,←hg]
  exact (abs_real_inner_le_norm G W).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphActualRealL2_square
#print axioms EMClassification.Tod4.actualGraphWeakScalarSource_transferred_price