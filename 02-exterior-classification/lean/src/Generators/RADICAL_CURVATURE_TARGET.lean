import TOD2_NORM_ACTUAL_CURVATURE_SYMMETRIES_R3
import TOD6_HORIZON_GENERATOR_PULLED_CHARTR_DETA
import TOD6_HORIZON_GENERATOR_ACTUAL_MIXED_RICCI_R3
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_generator_curvature_preserves_radical_target
    {G : Cov2} {x k Y Z t : SpaceTimeModel}
    (hN : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hD : IsUnit (G x).det)
    (ht : chartB G x k t ≠ 0)
    (hY : chartB G x k Y = 0)
    (hR : ∀ W, chartB G x k W = 0 → ∃ d : ℝ, chartR G x Z W k = d • k) :
    ∃ c : ℝ, chartR G x k Y Z = c • k := by
  let B := chartB G x
  let R := chartR G x k Y Z
  have hM := hN.self_of_nhds
  have hSlot (W : SpaceTimeModel) (hW : B k W = 0) : B R W = 0 := by
    obtain ⟨d,hd⟩ := hR W hW
    have hs := norm_actual_curvature_exchange_pairs hM hN k Y Z W
    unfold normLowerCurvature at hs
    rw [← horizon_generator_chartR_eq_normCurvature hM hN,
      ← horizon_generator_chartR_eq_normCurvature hM hN,hd] at hs
    rw [map_smul,smul_apply,hY,smul_zero] at hs
    exact hs
  refine ⟨B R t / B k t,?_⟩
  apply horizon_chartB_injective_of_det G x hD
  ext W
  rw [map_smul,smul_apply,smul_eq_mul]
  exact horizon_chart_covector_proportional (B R) (B k) t ht hSlot W

end
end EMClassification
#print axioms EMClassification.horizon_generator_curvature_preserves_radical_target
