import TOD6_HORIZON_GENERATOR_RADIAL_PARALLEL_CROSS_DERIVATIVE_R3

open Set Function
namespace EMClassification

/-- The exact ambient twice-covariant derivative and the ordinary
    derivative of its longitudinal read are connected without unfolding
    the inner field's Fréchet definition. -/
theorem horizon_actual_pulled_nabla_zero_written
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Cov2) (j W : E → SpaceTimeModel) (x n : E)
    (h : normCutPullNabla G j W x n = 0) :
    fderiv ℝ W x n + chartGamma G (j x) (fderiv ℝ j x n) (W x) = 0 := by
  rwa [normCutPullNabla] at h

end EMClassification
#print axioms EMClassification.horizon_actual_pulled_nabla_zero_written