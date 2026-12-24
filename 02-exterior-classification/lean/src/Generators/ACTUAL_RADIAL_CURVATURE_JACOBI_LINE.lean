import TOD6_HORIZON_GENERATOR_RADICAL_CURVATURE_TARGET
import TOD6_HORIZON_GENERATOR_PULLED_CHARTR_DETA

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The same real pullback connection on the sheet pays the kernel
invariance required by the transverse geodesic Jacobi equation. -/
theorem horizon_actual_radial_jacobi_curvature_preserves_generator
    (G : Cov2) (X V : SpaceModel → SpaceTimeModel)
    (η : SpaceModel → SpaceModel →L[ℝ] ℝ) {x : SpaceModel} {Z t : SpaceTimeModel}
    (hNear : ∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y)
    (hD : IsUnit (G (X x)).det)
    (hX : ContDiffAt ℝ (1+1) X x) (hV : ContDiffAt ℝ (1+1) V x)
    (hη : DifferentiableAt ℝ η x)
    (hRadical : ∀ᶠ y in 𝓝 x, ∀ a, normCutPullNabla G X V y a = η y a • V y)
    (hRef : chartB G (X x) (V x) t ≠ 0)
    (hZ : chartB G (X x) (V x) Z = 0)
    (hTang : ∀ u, chartB G (X x) (V x) u = 0 → ∃ a, fderiv ℝ X x a = u) :
    ∃ d : ℝ, -chartR G (X x) (V x) Z Z = d • V x := by
  have hs := horizon_generator_curvature_preserves_radical_target hNear hD hRef hZ
    (Z:=Z) (fun W hW => by
      obtain ⟨a,ha⟩ := hTang Z hZ
      obtain ⟨b,hb⟩ := hTang W hW
      refine ⟨fderiv ℝ (fun y => η y b) x a - fderiv ℝ (fun y => η y a) x b,?_⟩
      rw [←ha,←hb]
      exact horizon_generator_pulled_chartR_is_deta G X V η x a b hNear hX hV hη hRadical)
  obtain ⟨d,hd⟩ := hs
  exact ⟨-d,by rw [hd,neg_smul]⟩
end
end EMClassification
#print axioms EMClassification.horizon_actual_radial_jacobi_curvature_preserves_generator