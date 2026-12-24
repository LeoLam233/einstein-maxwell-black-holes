import NULL_AREA_AREA_FORMULA_R3
open Set Filter MeasureTheory
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The physical projection area estimate works for the complete admitted
piece, including the focal locus and multiple projected preimages. -/
theorem other_end_measurable_hit_piece_projected_area_le_physical_density
    (μ : Measure E) [μ.IsAddHaarMeasure] (D : Set E) (hD : MeasurableSet D)
    (F : E → E) (DF : E → E →L[ℝ] E)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (DF x) D x)
    (ρ : E → ℝ) (C : ℝ) (hJ : ∀ x ∈ D, |(DF x).det| ≤ C*ρ x) :
    μ (F '' D) ≤ ∫⁻ x in D, ENNReal.ofReal (C*ρ x) ∂μ := by
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hD hF).trans (lintegral_mono_ae ?_)
  exact (ae_restrict_iff' hD).2 (Eventually.of_forall (fun x hx => ENNReal.ofReal_le_ofReal (hJ x hx)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem other_end_measurable_projected_atlas_area_bound
    (μ : Measure E) (target : Set E) (S : ℕ → Set E) (F : ℕ → E → E)
    (B : ℕ → ENNReal) (C : ENNReal)
    (hCover : target ⊆ ⋃ j, F j '' S j)
    (hB : ∀ j, μ (F j '' S j) ≤ B j) (hTotal : (∑' j, B j) ≤ C) :
    μ target ≤ C := by
  exact ((measure_mono hCover).trans (measure_iUnion_le _)).trans
    ((ENNReal.tsum_le_tsum hB).trans hTotal)

end
end EMClassification
#print axioms EMClassification.other_end_measurable_hit_piece_projected_area_le_physical_density
#print axioms EMClassification.other_end_measurable_projected_atlas_area_bound