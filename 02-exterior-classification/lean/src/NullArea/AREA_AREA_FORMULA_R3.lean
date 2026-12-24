import Mathlib.MeasureTheory.Function.Jacobian

open Set Filter MeasureTheory
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The original same-dimensional critical image is null. This is
the change-of-variables upper bound and needs no regularity of the
height graph, and no injectivity on the critical portion. -/
theorem rayFlux_critical_image_null (hD : MeasurableSet D)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x)
    (hdet : ∀ x ∈ D, (f' x).det = 0) : μ (f '' D) = 0 := by
  apply le_antisymm _ bot_le
  have he : (fun x => ENNReal.ofReal |(f' x).det|) =ᵐ[μ.restrict D] (fun _ => 0) :=
    (ae_restrict_iff' hD).2
      (Eventually.of_forall fun x hx => by simp only [hdet x hx,abs_zero,ENNReal.ofReal_zero])
  have h : (∫⁻ x in D, ENNReal.ofReal |(f' x).det| ∂μ) = 0 := by
    simpa only [lintegral_zero] using lintegral_congr_ae he
  change μ (f '' D) ≤ (0 : ENNReal)
  rw [← h]
  exact addHaar_image_le_lintegral_abs_det_fderiv μ hD hf'

/-- The same projected Jacobian transports both absolute-integrability
and the signed chart flux on an injective admitted ray piece. -/
theorem rayFlux_chart_area_change (hD : MeasurableSet D)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x) (hinj : InjOn f D) (v : E → ℝ) :
    (IntegrableOn v (f '' D) μ ↔ IntegrableOn (fun x => |(f' x).det| * v (f x)) D μ) ∧
      (∫ x in f '' D, v x ∂μ) = ∫ x in D, |(f' x).det| * v (f x) ∂μ := by
  simpa only [smul_eq_mul] using
    And.intro (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hD hf' hinj v)
      (integral_image_eq_integral_abs_det_fderiv_smul μ hD hf' hinj v)

end EMClassification

#print axioms EMClassification.rayFlux_critical_image_null
#print axioms EMClassification.rayFlux_chart_area_change
