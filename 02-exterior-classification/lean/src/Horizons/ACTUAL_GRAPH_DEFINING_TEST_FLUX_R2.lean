import TOD6_HORIZON_GRAPH_FLUX_FOR_CUT_BASE_TEST_R2
import TOD6_HORIZON_ZERO_LEVEL_CONORMAL_SQUARE

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

def horizonActualGraphDefining (b : SpaceModel → ℝ) (y : SpaceTimeModel) : ℝ :=
  y 0 - b (nullAreaGraphProjection y)

theorem horizon_actual_graph_defining_fderiv
    (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x) :
    let X := fluxBoxFrame 1 (by norm_num) (b x,x)
    horizonActualGraphDefining b X = 0 ∧
    HasFDerivAt (horizonActualGraphDefining b)
      ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0) -
        (fderiv ℝ b x).comp nullAreaGraphProjection) X := by
  dsimp only
  let X := fluxBoxFrame 1 (by norm_num) (b x,x)
  obtain ⟨hX₀,hX₁⟩ := nullArea_fluxBoxFrame_one_coords (b x) x
  have hD : HasFDerivAt b (fderiv ℝ b x) (nullAreaGraphProjection X) :=
    hX₁.symm ▸ hb.hasFDerivAt
  refine ⟨?_,(PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).hasFDerivAt.sub
    (hD.comp X nullAreaGraphProjection.hasFDerivAt)⟩
  change X 0 - b (nullAreaGraphProjection X) = 0
  rw [hX₀,hX₁,sub_self]

theorem horizon_actual_graph_defining_test_flux
    (G : Cov2) (b : SpaceModel → ℝ) (ψ : SpaceModel → ℝ) (χ : SpaceTimeModel → ℝ)
    (x : SpaceModel) (hb : DifferentiableAt ℝ b x)
    (hψ : DifferentiableAt ℝ ψ x) :
    let r := horizonActualGraphDefining b
    let F := fun y => r y*χ y*ψ (nullAreaGraphProjection y)
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y : SpaceModel => J (b y,y)
    let ρ := chartVolumeDensity G ∘ X
    let Y := fun y => J.symm (chartGradient G F (X y))
    (∀ᶠ y in 𝓝 (X x), χ y = 1) → IsUnit (G (X x)).det →
    nullAreaGraphFluxDensity b ρ Y x =
      ψ x * (chartVolumeDensity G (X x) *
        chartB G (X x) (chartGradient G r (X x)) (chartGradient G r (X x))) := by
  dsimp only
  intro hχ hG
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  let r := horizonActualGraphDefining b
  let φ := fun y => ψ (nullAreaGraphProjection y)
  let F := fun y => r y*χ y*φ y
  let Z := chartGradient G F (X x)
  obtain ⟨hZero,hDr⟩ := horizon_actual_graph_defining_fderiv b x hb
  have hX := (nullArea_fluxBoxFrame_one_coords (b x) x).2
  have hφ : DifferentiableAt ℝ φ (X x) :=
    (show DifferentiableAt ℝ ψ (nullAreaGraphProjection (X x)) from hX.symm ▸ hψ).comp
      (X x) nullAreaGraphProjection.differentiableAt
  have hProj : (J.symm Z).2 = nullAreaGraphProjection Z := by
    ext i
    rw [(nullArea_fluxBoxFrame_one_symm_coords Z).2,nullAreaGraphProjection_apply]
  rw [nullArea_graphFluxDensity_linear_read]
  change chartVolumeDensity G (X x)*((J.symm Z).1-fderiv ℝ b x (J.symm Z).2) = _
  rw [(nullArea_fluxBoxFrame_one_symm_coords Z).1,hProj]
  have hRead : fderiv ℝ r (X x) Z = Z 0 - fderiv ℝ b x (nullAreaGraphProjection Z) := by
    rw [hDr.fderiv]
    rfl
  rw [← hRead]
  have he := horizon_zero_level_test_conormal_square G hDr.differentiableAt hφ hZero hχ hG
  simpa only [φ,hX] using he

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_defining_fderiv
#print axioms EMClassification.horizon_actual_graph_defining_test_flux
