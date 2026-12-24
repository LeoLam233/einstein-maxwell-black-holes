import NULL_AREA_AREA_FORMULA_R3
import Mathlib.MeasureTheory.Measure.WithDensity

open Set Filter Function MeasureTheory
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Written metric or induced-area densities give exactly the same
measure on a chart overlap when related by the genuine determinant
formula. No a priori finiteness of the overlap is required. -/
theorem nullArea_density_transport {D : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hD : MeasurableSet D) (hI : MeasurableSet (f '' D))
    (hd : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x) (hi : InjOn f D)
    (w v : E → ℝ)
    (hread : ∀ x ∈ D, w x = |(f' x).det| * v (f x)) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))) D =
      (μ.withDensity (fun y => ENNReal.ofReal (v y))) (f '' D) := by
  rw [withDensity_apply _ hD,withDensity_apply _ hI,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hD hd hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [hread x hx,ENNReal.ofReal_mul (abs_nonneg _)]

end EMClassification
#print axioms EMClassification.nullArea_density_transport
