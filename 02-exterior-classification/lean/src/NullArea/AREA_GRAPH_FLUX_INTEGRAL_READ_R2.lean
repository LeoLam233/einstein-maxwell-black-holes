import NULL_AREA_ACTUAL_BRANCH_AE_FLUX
import NULL_AREA_BOX_WEIGHTED_DIVERGENCE_R4

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Assemble the four scalar FTC boundary terms into the signed
graph density with its original Lorentzian measure factor. -/
theorem nullArea_graphFlux_integral_read (b ρ : SpaceModel → ℝ)
    (V : SpaceModel → ℝ × SpaceModel) (μ : Measure SpaceModel)
    (hu : Integrable (fun y => ρ y * (V y).1) μ)
    (hh : ∀ i : Fin 3, Integrable (fun y =>
      ρ y * (fderiv ℝ b y (nullAreaWrittenAxis i) * (V y).2 i)) μ) :
    (∫ y, nullAreaGraphFluxDensity b ρ V y ∂μ) =
      (∫ y, ρ y * (V y).1 ∂μ) -
      ∑ i : Fin 3, (∫ y, ρ y * (fderiv ℝ b y (nullAreaWrittenAxis i) * (V y).2 i) ∂μ) := by
  let w := fun (i : Fin 3) (y : SpaceModel) =>
    ρ y * (fderiv ℝ b y (nullAreaWrittenAxis i) * (V y).2 i)
  have he : nullAreaGraphFluxDensity b ρ V = fun y =>
      ρ y * (V y).1 - ∑ i : Fin 3, w i y := by
    funext y
    simp only [nullAreaGraphFluxDensity,mul_sub,Finset.mul_sum,w]
  rw [he,integral_sub hu (integrable_finsetSum _ (fun i _ => hh i)),
    integral_finsetSum _ (fun i _ => hh i)]

end
end EMClassification
#print axioms EMClassification.nullArea_graphFlux_integral_read
