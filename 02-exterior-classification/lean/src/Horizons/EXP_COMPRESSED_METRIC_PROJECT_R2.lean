import TOD6_HORIZON_SCREEN_PARAMETER_COMPRESS_R3
import TOD6_HORIZON_BOOST_IMMERSION_SECOND_ZERO_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- If an actual support pullback is represented by a compressed
source map, its differentiated metric slots factor through the
same projection. This keeps track of the derivative as well as
the point values. -/
theorem horizon_exp_compressed_metric_project
    (G : Cov2) (V : SpaceModel → SpaceTimeModel) (x : SpaceModel)
    (R : SpaceModel →L[ℝ] SpaceModel)
    (hV : V =ᶠ[𝓝 x] V ∘ R) (hD : DifferentiableAt ℝ V (R x)) (a b : SpaceModel) :
    immersionMetric G V x a b =
      immersionMetric G V (R x) (R a) (R b) := by
  have h := hD.hasFDerivAt.comp x R.hasFDerivAt
  have hE : V x = V (R x) := hV.self_of_nhds
  unfold immersionMetric
  rw [hV.fderiv_eq,h.fderiv,hE,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]

/-- If a physical metric slot equals that of a collapsed
source parameterization, any vector in the collapse kernel
is orthogonal to every support tangent. -/
theorem horizon_exp_compressed_metric_null_direction
    (G : Cov2) (W V : SpaceModel → SpaceTimeModel) (x k : SpaceModel)
    (R : SpaceModel →L[ℝ] SpaceModel)
    (hV : V =ᶠ[𝓝 x] V ∘ R) (hD : DifferentiableAt ℝ V (R x))
    (hMetric : ∀ a b, immersionMetric G W x a b = immersionMetric G V x a b)
    (hk : R k = 0) :
    ∀ b, immersionMetric G W x k b = 0 := by
  intro b
  rw [hMetric,horizon_exp_compressed_metric_project G V x R hV hD,hk]
  simp only [immersionMetric,map_zero,zero_apply]

end
end EMClassification
#print axioms EMClassification.horizon_exp_compressed_metric_project
#print axioms EMClassification.horizon_exp_compressed_metric_null_direction

