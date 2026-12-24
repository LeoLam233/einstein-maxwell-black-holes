import TOD4_GRAPH_APPENDIX_ACTUAL_UNIFORM_H1_PRICE_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_DILATION_SOURCE_R4

/-! Pull the actual normalized H¹ price back to the same original
graph quotient. The gradient gives r² and the volume exactly
r⁻³. The smaller ball lives inside the checked Moser cube. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_square_gradient_integrableOn_ball
    (w : SpaceModel→ℝ) (C : NNReal) (hw : LipschitzWith C w)
    (a : SpaceModel) (r : ℝ) :
    IntegrableOn (fun x=>‖fderiv ℝ w x‖^2) (ball a r) volume := by
  let μ := (volume : Measure SpaceModel).restrict (ball a r)
  let _ : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure SpaceModel).restrict (ball a r)) univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall a r).measure_lt_top⟩
  apply memLp_one_iff_integrable.mp
  exact MemLp.of_bound ((measurable_fderiv ℝ w).aestronglyMeasurable.norm.pow 2) (C^2)
    (Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hw) _))

theorem actualGraph_energy_pullback_ball
    (w v : SpaceModel→ℝ) (z : SpaceModel) (r h : ℝ) (hr : 0<r) (_hh : 0<h)
    (hD : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈ball (0:SpaceModel) h →
      ∀ a : SpaceModel,fderiv ℝ v y a=r*fderiv ℝ w (actualGraphDilate z r y) a) :
    (∫ x in ball z (r*h),‖fderiv ℝ w x‖^2)=
      r*(∫ y in ball (0:SpaceModel) h,‖fderiv ℝ v y‖^2) := by
  let J := actualGraphDilate z r
  let X := ball z (r*h)
  let Y := ball (0:SpaceModel) h
  let A := X.indicator (fun x=>‖fderiv ℝ w x‖^2)
  let B := Y.indicator (fun y=>‖fderiv ℝ v y‖^2)
  have dom (y : SpaceModel) : J y∈X ↔ y∈Y := by
    unfold J X Y actualGraphDilate
    rw [mem_ball,mem_ball,dist_eq_norm,dist_zero_right,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_mul_iff_of_pos_left hr
  have E : B=ᵐ[(volume : Measure SpaceModel)] fun y=>r^2*A (J y) := by
    filter_upwards [hD] with y hy
    by_cases q : y∈Y
    · have H : fderiv ℝ v y=r • fderiv ℝ w (J y) := by
        ext a
        exact hy q a
      change Y.indicator (fun y=>‖fderiv ℝ v y‖^2) y=
        r^2*X.indicator (fun x=>‖fderiv ℝ w x‖^2) (J y)
      rw [indicator_of_mem q,indicator_of_mem ((dom y).mpr q),H,norm_smul,
        Real.norm_eq_abs,abs_of_pos hr,mul_pow]
    · change Y.indicator (fun y=>‖fderiv ℝ v y‖^2) y=
        r^2*X.indicator (fun x=>‖fderiv ℝ w x‖^2) (J y)
      rw [indicator_of_notMem q,indicator_of_notMem (fun q'=>q ((dom y).mp q')),mul_zero]
  have H := integral_congr_ae E
  rw [integral_const_mul] at H
  change (∫ y,B y)=r^2*(∫ y,A (actualGraphDilate z r y)) at H
  rw [actualGraph_dilation_volume_exact z hr A] at H
  have m : r*r^2*(r^3)⁻¹=1 := by
    rw [show r*r^2=r^3 by ring,mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]
  have O : (∫ x,A x)=r*(∫ y,B y) := by rw [H,←mul_assoc,←mul_assoc,m,one_mul]
  change (∫ x in X,‖fderiv ℝ w x‖^2)=r*(∫ y in Y,‖fderiv ℝ v y‖^2)
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  exact O

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_square_gradient_integrableOn_ball
#print axioms EMClassification.Tod4.actualGraph_energy_pullback_ball
