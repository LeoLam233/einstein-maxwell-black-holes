import TOD6_HORIZON_GENERATOR_PULLED_CHARTR_DETA

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

theorem horizon_generator_deta_annihilates_radical
    (G : Cov2) (j V : SpaceModel → SpaceTimeModel)
    (η : SpaceModel → SpaceModel →L[ℝ] ℝ) (x ℓ a u v : SpaceModel)
    (hN : ∀ᶠ y in 𝓝 (j x), MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (1+1) j x) (hV : ContDiffAt ℝ (1+1) V x)
    (hη : DifferentiableAt ℝ η x)
    (hRadical : ∀ᶠ y in 𝓝 x, ∀ w, normCutPullNabla G j V y w = η y w • V y)
    (hL : fderiv ℝ j x ℓ = V x)
    (hScreen : LightScreen (chartB G (j x)) (V x) (fderiv ℝ j x u) (fderiv ℝ j x v))
    (hNull : chartB G (j x) (V x) (V x) = 0)
    {t : SpaceTimeModel} (ht : chartB G (j x) (V x) t ≠ 0)
    (hRic : (fun i => V x i) ⬝ᵥ (Matrix.of (ricci G (j x)) *ᵥ fun i => fderiv ℝ j x a i) = 0) :
    fderiv ℝ (fun y => η y a) x ℓ - fderiv ℝ (fun y => η y ℓ) x a = 0 := by
  have hC := fun b => horizon_generator_pulled_chartR_is_deta G j V η x b a hN hj hV hη hRadical
  have hℓ := hC ℓ
  rw [hL] at hℓ
  have hD := horizon_generator_curvature_radical_eigenvalue_eq_mixed_Ricci
    hN hScreen hNull ht hℓ ⟨_,hC u⟩ ⟨_,hC v⟩
  exact hD.symm.trans hRic

end
end EMClassification
#print axioms EMClassification.horizon_generator_deta_annihilates_radical
