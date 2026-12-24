import TOD6_HORIZON_GENERATOR_PULLED_CURVATURE_DETA_R3
import TOD6_HORIZON_GENERATOR_MIXED_CURVATURE_TRACE_R3

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

theorem horizon_generator_chartR_eq_normCurvature
    {G : Cov2} {y : SpaceTimeModel}
    (hM : MetricConnectionAt G y)
    (hN : ∀ᶠ z in 𝓝 y, MetricConnectionAt G z) (a b c : SpaceTimeModel) :
    chartR G y a b c = normChartCurvature G y a b c := by
  have hSwap (u v w : SpaceTimeModel) :
      fderiv ℝ (chartGamma G) y u v w = fderiv ℝ (chartGamma G) y u w v := by
    have hNear : (fun z => chartGamma G z v w) =ᶠ[𝓝 y]
        (fun z => chartGamma G z w v) := hN.mono (fun z hz => hz.torsion v w)
    have deriv_eq (d e : SpaceTimeModel) :
        fderiv ℝ (fun z => chartGamma G z d e) y u =
          fderiv ℝ (chartGamma G) y u d e := by
      have h := ((hM.Γ.hasFDerivAt.clm_apply (hasFDerivAt_const d y)).clm_apply
        (hasFDerivAt_const e y)).fderiv
      simpa [ContinuousLinearMap.flip_apply] using
        congrArg (fun D : SpaceTimeModel →L[ℝ] SpaceTimeModel => D u) h
    rw [← deriv_eq,← deriv_eq,hNear.fderiv_eq]
  unfold chartR normChartCurvature
  rw [hSwap a c b,hSwap b c a,hM.torsion c b,hM.torsion c a]

theorem horizon_generator_pulled_chartR_is_deta
    (G : Cov2) (j V : SpaceModel → SpaceTimeModel)
    (η : SpaceModel → SpaceModel →L[ℝ] ℝ) (x a b : SpaceModel)
    (hN : ∀ᶠ y in 𝓝 (j x), MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (1+1) j x) (hV : ContDiffAt ℝ (1+1) V x)
    (hη : DifferentiableAt ℝ η x)
    (hRadical : ∀ᶠ y in 𝓝 x, ∀ c, normCutPullNabla G j V y c = η y c • V y) :
    chartR G (j x) (fderiv ℝ j x a) (fderiv ℝ j x b) (V x) =
      (fderiv ℝ (fun y => η y b) x a - fderiv ℝ (fun y => η y a) x b) • V x := by
  rw [horizon_generator_chartR_eq_normCurvature hN.self_of_nhds hN]
  exact horizon_generator_pulled_curvature_is_deta G j V η x a b hN.self_of_nhds hj hV hη hRadical

end
end EMClassification
#print axioms EMClassification.horizon_generator_pulled_chartR_is_deta
