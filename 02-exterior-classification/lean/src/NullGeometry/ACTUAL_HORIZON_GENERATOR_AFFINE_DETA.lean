import TOD6_HORIZON_GENERATOR_PULLED_ETA_DERIVATIVE_R2
import TOD6_HORIZON_GENERATOR_DETA_RADICAL
import TOD6_HORIZON_GENERATOR_AFFINE_MIXED_RICCI
import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME

open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actual_horizon_affine_generator_deta
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (X : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    (x ℓ a : SpaceModel) (t : SpaceTimeModel)
    (hz : z₀+L (X x) ∈ (extChartAt STModel p).target) :
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let η := horizonGeneratorPulledEta G X k t
    (∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y) →
    ContDiffAt ℝ (1+1) X x → ContDiffAt ℝ (1+1) k (X x) →
    fderiv ℝ X x ℓ = k (X x) →
    chartB G (X x) (k (X x)) (k (X x)) = 0 →
    (∀ u, chartB G (X x) (k (X x)) u = 0 → ∃ w, fderiv ℝ X x w = u) →
    (∀ u, chartB G (X x) (k (X x)) u = 0 →
      chartB (coordTensor H.F p) (z₀+L (X x)) (L (k (X x))) (L u) = 0) →
    (∀ᶠ s in 𝓝 x,
      DifferentiableAt ℝ X s ∧ DifferentiableAt ℝ k (X s) ∧ IsUnit (G (X s)).det ∧
      chartB G (X s) (k (X s)) t ≠ 0 ∧
      (∀ a, chartB G (X s) (k (X s)) (fderiv ℝ X s a) = 0) ∧
      ∀ u v, chartB G (X s) (k (X s)) u = 0 → chartB G (X s) (k (X s)) v = 0 →
        chartB G (X s) (chartCovariantVectorSlot G k (X s) u) v = 0) →
    fderiv ℝ (fun y => η y a) x ℓ - fderiv ℝ (fun y => η y ℓ) x a = 0 := by
  dsimp only
  intro hN hX hk hL hNull hTangent hF hData
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let η := horizonGeneratorPulledEta G X k t
  have hData₀ := hData.self_of_nhds
  have ht := hData₀.2.2.2.1
  have hTan := hData₀.2.2.2.2.1
  have hRadical : ∀ᶠ s in 𝓝 x, ∀ c,
      normCutPullNabla G X (k ∘ X) s c = η s c • (k ∘ X) s := by
    filter_upwards [hData] with s hs
    intro c
    exact horizon_generator_pullNabla_is_pulledEta G X k s t hs.1 hs.2.1 hs.2.2.1
      hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 c
  have hη := horizon_generator_pulledEta_differentiable G X k x t hN hX hk ht
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z₀ (X x) L hz
  obtain ⟨Q₁,Q₂,hQ⟩ := horizon_lightScreen_from_written_Lorentz_frame _ E hE (k (X x))
  obtain ⟨u,hu⟩ := hTangent Q₁ hQ.kX
  obtain ⟨v,hv⟩ := hTangent Q₂ hQ.kY
  have hScreen : LightScreen (chartB G (X x)) (k (X x)) (fderiv ℝ X x u) (fderiv ℝ X x v) := by
    rwa [hu,hv]
  have hRic := H.actual_horizon_affine_mixed_Ricci_zero p z₀ L hz (k (X x)) (fderiv ℝ X x a) t
    ht (hTan a) hF
  exact horizon_generator_deta_annihilates_radical G X (k ∘ X) η x ℓ a u v
    hN hX (hk.comp x hX) hη hRadical hL hScreen hNull ht hRic

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_generator_deta
