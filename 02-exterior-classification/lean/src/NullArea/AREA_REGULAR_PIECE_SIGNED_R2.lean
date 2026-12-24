import NULL_AREA_AREA_FORMULA_R3

open Set Filter Function MeasureTheory
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Pointwise signed Gram cancellation within the actual graph
coincidence set becomes one absolutely integrable ray contribution.
This never exchanges the unsigned area with the signed test derivative. -/
theorem nullArea_regular_piece_signed (D : Set E) (f : E → E) (f' : E → E →L[ℝ] E)
    (hm : MeasurableSet D) (hd : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x)
    (hi : InjOn f D) (v w : E → ℝ) (hv : IntegrableOn v (f '' D) μ)
    (hw : ∀ᵐ x ∂μ.restrict D, |(f' x).det| * v (f x) = w x) :
    IntegrableOn w D μ ∧
      (∫ x in D, ‖w x‖ ∂μ) = ∫ y in f '' D, ‖v y‖ ∂μ ∧
      (∫ x in D, w x ∂μ) = ∫ y in f '' D, v y ∂μ := by
  have h := rayFlux_chart_area_change μ hm hd hi v
  have hW : IntegrableOn w D μ := (h.1.mp hv).congr hw
  have hN := (rayFlux_chart_area_change μ hm hd hi (fun y => ‖v y‖)).2
  have he : ∀ᵐ x ∂μ.restrict D, |(f' x).det| * ‖v (f x)‖ = ‖w x‖ := by
    filter_upwards [hw] with x hx
    simp only [← hx,norm_mul,Real.norm_eq_abs,abs_abs]
  exact ⟨hW,(integral_congr_ae he).symm.trans hN.symm,
    (integral_congr_ae hw).symm.trans h.2.symm⟩

end EMClassification
#print axioms EMClassification.nullArea_regular_piece_signed
