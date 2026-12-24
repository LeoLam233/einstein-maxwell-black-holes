import TOD2_NORM_GAUSS_METRIC

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The longitudinal null generator of the actual limiting
exponential immersion has zero second fundamental form. The mixed
metric coefficients vanish on a neighborhood, and every coefficient
is pulled back from the screen along the longitudinal projection. -/
theorem horizon_boost_immersion_second_form_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Cov2) (j : SpaceModel → SpaceTimeModel) (x k : SpaceModel)
    (m : MetricConnectionAt G (j x)) (jG : MetricJetAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x)
    (P : SpaceModel →L[ℝ] Y) (hPk : P k = 0)
    (S : SpaceModel → SpaceModel → Y → ℝ)
    (hS : ∀ a b, DifferentiableAt ℝ (S a b) (P x))
    (hRead : ∀ a b, (fun y => immersionMetric G j y a b) =ᶠ[𝓝 x] (S a b ∘ P))
    (h01 : ∀ a, (fun y => immersionMetric G j y k a) =ᶠ[𝓝 x] 0)
    (h10 : ∀ a, (fun y => immersionMetric G j y a k) =ᶠ[𝓝 x] 0) :
    ∀ a b, chartB G (j x) (fderiv ℝ j x b) (immersionSecond G j x a k) = 0 := by
  intro a b
  have h₁ : immersionDM G j x a k b = 0 := by
    rw [immersionDM,(h01 b).fderiv_eq]
    change fderiv ℝ (fun _ : SpaceModel => (0:ℝ)) x a = 0
    simp
  have h₂ : immersionDM G j x k a b = 0 := by
    unfold immersionDM
    rw [(hRead a b).fderiv_eq]
    have hD := (hS a b).hasFDerivAt.comp x P.hasFDerivAt
    rw [hD.fderiv,ContinuousLinearMap.comp_apply,hPk,map_zero]
  have h₃ : immersionDM G j x b a k = 0 := by
    rw [immersionDM,(h10 a).fderiv_eq]
    change fderiv ℝ (fun _ : SpaceModel => (0:ℝ)) x b = 0
    simp
  have hK := norm_cut_real_tangential_koszul G j x a k b m jG hj
  rw [h₁,h₂,h₃] at hK
  linarith only [hK]

end
end EMClassification
#print axioms EMClassification.horizon_boost_immersion_second_form_zero

