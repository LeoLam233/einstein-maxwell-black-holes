import TOD4_GRAPH_ACTUAL_OUTER_TRUE_RAY_AE_FRECHET_R4
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The exact original height may only be Lipschitz after clipping
and zero extension at the reference sphere. Integrate its true
segment derivative almost everywhere, without reinstating a C¹
assumption on the truncated height. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualOuterHeight_same_actual_ray_is_lipschitz_with_its_true_speed
    (x y : SpaceModel) :
    LipschitzWith ‖y-x‖₊ (fun t=>actualOuterHeightRayMap x t y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm,Real.dist_eq]
  have E : actualOuterHeightRayMap x s y-actualOuterHeightRayMap x t y=(s-t) • (y-x) := by
    unfold actualOuterHeightRayMap
    rw [sub_smul]
    abel
  rw [E,norm_smul,Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)

theorem actualOuterHeight_actual_Lipschitz_height_ray_first_variation
    (w : SpaceModel→ℝ) {K : NNReal} (Lip : LipschitzWith K w) (x : SpaceModel) :
    ∀ᵐ y ∂(volume : Measure SpaceModel), |w x-w y|≤
      ∫ t in Ioc (0:ℝ) 1,‖y-x‖*‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖ := by
  filter_upwards [actualOuterHeight_almost_every_true_ray_reads_same_cartesian_differential x w Lip]
    with y Y
  let v : ℝ→ℝ := fun t=>w (actualOuterHeightRayMap x t y)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have AC : AbsolutelyContinuousOnInterval v 0 1 :=
    (Lip.comp (actualOuterHeight_same_actual_ray_is_lipschitz_with_its_true_speed x y)).lipschitzOnWith.absolutelyContinuousOnInterval
  have V₀ : v 0=w x := by simp [v,actualOuterHeightRayMap]
  have V₁ : v 1=w y := by
    change w (x+(1:ℝ) • (y-x))=w y
    rw [one_smul,show x+(y-x)=y by abel]
  have FTC := AC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one,V₀,V₁] at FTC
  have N : |w x-w y|≤∫ t,‖deriv v t‖ ∂ν := by
    rw [abs_sub_comm,←FTC]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=ν) (deriv v))
  let h := fun t=>‖y-x‖*‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖
  have fM : Measurable (fun t => ‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖) :=
    (measurable_fderiv ℝ w).norm.comp
      (actualOuterHeight_same_actual_ray_is_lipschitz_with_its_true_speed x y).continuous.measurable
  let : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable h ν := (integrable_const (‖y-x‖*(K:ℝ))).mono'
    ((measurable_const.mul fM).aestronglyMeasurable) (Eventually.of_forall fun t=>by
      change ‖‖y-x‖*‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖‖≤‖y-x‖*(K:ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz (𝕜:=ℝ) Lip) (norm_nonneg _))
  have D : ∀ᵐ t ∂ν,‖deriv v t‖≤h t := by
    filter_upwards [Y] with t T
    rw [show deriv v t=fderiv ℝ w (actualOuterHeightRayMap x t y) (y-x) from T.deriv]
    change ‖fderiv ℝ w (actualOuterHeightRayMap x t y) (y-x)‖≤
      ‖y-x‖*‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖
    rw [mul_comm]
    exact (fderiv ℝ w _).le_opNorm _
  exact N.trans (integral_mono_ae AC.intervalIntegrable_deriv.1.norm hi D)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_same_actual_ray_is_lipschitz_with_its_true_speed
#print axioms EMClassification.Tod4.actualOuterHeight_actual_Lipschitz_height_ray_first_variation
