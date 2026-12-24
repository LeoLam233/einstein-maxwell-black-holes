import NULL_AREA_AREA_FORMULA_R3
import NULL_AREA_CUT_GRAPH_MEASURE

open Set Filter MeasureTheory
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- In equal dimensions a measure-zero terminal parameter piece has
zero projected volume if the actual projection has a derivative on
the piece. This is the upper area formula, so the terminal locus
itself needs neither a derivative nor continuity of the affine cut. -/
theorem rayFlux_null_parameter_image {D : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hD : MeasurableSet D) (hzero : μ D = 0)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x) : μ (f '' D) = 0 := by
  apply le_antisymm _ bot_le
  have hμ : μ.restrict D = 0 := Measure.restrict_eq_zero.mpr hzero
  change μ (f '' D) ≤ (0 : ENNReal)
  simpa only [hμ,lintegral_zero_measure] using
    addHaar_image_le_lintegral_abs_det_fderiv μ hD hf'

/-- The local terminal projections may be different branch maps; the
actual set of all their projected endpoints is still null. -/
theorem rayFlux_countable_null_parameter_images
    (D : ℕ → Set E) (f : ℕ → E → E) (f' : ℕ → E → E →L[ℝ] E)
    (hD : ∀ n, MeasurableSet (D n)) (hz : ∀ n, μ (D n) = 0)
    (hDiff : ∀ n x, x ∈ D n → HasFDerivWithinAt (f n) (f' n x) (D n) x) :
    μ (⋃ n, f n '' D n) = 0 :=
  measure_iUnion_null fun n => rayFlux_null_parameter_image μ (hD n) (hz n) (hDiff n)

end EMClassification
#print axioms EMClassification.rayFlux_null_parameter_image
#print axioms EMClassification.rayFlux_countable_null_parameter_images
