import TOD6_HORIZON_EXP_COMPRESSED_METRIC_PROJECT_R2
import TOD6_HORIZON_SCREEN_PARAMETER_COMPRESS_R3
import TOD6_HORIZON_BOOST_IMMERSION_SECOND_ZERO_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_source_exp_collapsed_parameter
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (U V : SpaceTimeModel) :
    let j := fun x => A.exp (z,horizonScreenParameterCLM 0 U V x)
    j = j ∘ horizonScreenCompression 0 := by
  dsimp only
  funext x
  change A.exp (z,horizonScreenParameterCLM 0 U V x) =
    A.exp (z,horizonScreenParameterCLM 0 U V (horizonScreenCompression 0 x))
  rw [horizon_screen_parameter_after_compression,horizonScreenParameterCLM_read]
  simp only [smul_zero,zero_add]

/-- The differentiated induced-metric equality makes the null
second fundamental form vanish in the same true exponential graph,
with the null parameter axis as generator. -/
theorem horizon_actual_compressed_null_second
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (U V : SpaceTimeModel)
    (W : SpaceModel → SpaceTimeModel) (x : SpaceModel)
    (m : MetricConnectionAt G (W x)) (jG : MetricJetAt G (W x))
    (hW : ContDiffAt ℝ (1+1) W x) :
    let j := fun y => A.exp (z,horizonScreenParameterCLM 0 U V y)
    let R := horizonScreenCompression 0
    let k := nullAreaWrittenAxis 0
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ j (R y)) →
    (∀ a b, DifferentiableAt ℝ (fun y => immersionMetric G j y (R a) (R b)) (R x)) →
    (∀ᶠ y in 𝓝 x, ∀ a b, immersionMetric G W y a b = immersionMetric G j y a b) →
    ∀ a b, chartB G (W x) (fderiv ℝ W x b) (immersionSecond G W x a k) = 0 := by
  dsimp only
  intro hD hS hM
  let j := fun y => A.exp (z,horizonScreenParameterCLM 0 U V y)
  let R := horizonScreenCompression 0
  let k := nullAreaWrittenAxis 0
  have hk : R k = 0 := (horizonScreenCompression_apply_axis 0).1.trans (zero_smul ℝ _)
  have hC : j = j ∘ R := horizon_source_exp_collapsed_parameter A U V
  have hRead : ∀ a b,
      (fun y => immersionMetric G W y a b) =ᶠ[𝓝 x]
        ((fun y => immersionMetric G j y (R a) (R b)) ∘ R) := by
    intro a b
    filter_upwards [hM,hD] with y hm hd
    exact (hm a b).trans (horizon_exp_compressed_metric_project G j y R
      (Filter.Eventually.of_forall fun _ => congrFun hC _) hd a b)
  have hL (a : SpaceModel) : (fun y => immersionMetric G W y k a) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hRead k a] with y hy
    simpa [Function.comp_def,hk,immersionMetric] using hy
  have hR (a : SpaceModel) : (fun y => immersionMetric G W y a k) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hRead a k] with y hy
    simpa [Function.comp_def,hk,immersionMetric] using hy
  exact horizon_boost_immersion_second_form_zero G W x k m jG hW R hk
    (fun a b y => immersionMetric G j y (R a) (R b)) hS hRead hL hR

end
end EMClassification
#print axioms EMClassification.horizon_source_exp_collapsed_parameter
#print axioms EMClassification.horizon_actual_compressed_null_second
