import NULL_AREA_GRADIENT_READ
import RAY_ACTUAL_PHASE_JET_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The gradient of the same scalar test commutes with a written
metric isometry. The test may be transported by a genuine stationary
map or merely re-expressed in another original coordinate chart. -/
theorem chartGradient_isometry {G G' : Cov2} {F : SpaceTimeModel → SpaceTimeModel}
    {z : SpaceTimeModel} {φ φ' : SpaceTimeModel → ℝ}
    (hi : WrittenIsometryAt G G' F z)
    (hφ' : DifferentiableAt ℝ φ' (F z))
    (hread : φ' ∘ F =ᶠ[𝓝 z] φ)
    (hg : IsUnit (G z).det) (hg' : IsUnit (G' (F z)).det)
    (hsur : Surjective (fderiv ℝ F z))
    (hnd : ∀ u v : SpaceTimeModel,
      (∀ w : SpaceTimeModel, chartB G' (F z) w u = chartB G' (F z) w v) → u = v) :
    chartGradient G' φ' (F z) = fderiv ℝ F z (chartGradient G φ z) := by
  let J := fderiv ℝ F z
  have hD := hφ'.hasFDerivAt.comp z (hi.smooth.differentiableAt (by decide)).hasFDerivAt
  have hh : fderiv ℝ φ z = (fderiv ℝ φ' (F z)).comp J :=
    (hD.congr_of_eventuallyEq hread.symm).fderiv
  apply hnd
  intro w
  obtain ⟨v,rfl⟩ := hsur w
  change chartB G' (F z) (J v) (chartGradient G' φ' (F z)) =
    chartB G' (F z) (J v) (J (chartGradient G φ z))
  calc
    _ = fderiv ℝ φ' (F z) (J v) := chartGradient_pair _ _ _ _ hg'
    _ = fderiv ℝ φ z v := (congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L v) hh).symm
    _ = chartB G z v (chartGradient G φ z) := (chartGradient_pair _ _ _ _ hg).symm
    _ = _ := (hi.pair v (chartGradient G φ z)).symm

end
end EMClassification
#print axioms EMClassification.chartGradient_isometry
