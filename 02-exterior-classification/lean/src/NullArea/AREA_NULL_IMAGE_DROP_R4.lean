import NULL_AREA_COUNTABLE_TRANSPORT
import NULL_AREA_TERMINAL_IMAGE_R2

open Set Filter Function MeasureTheory
namespace EMClassification

variable {E : Type*} [MeasurableSpace E]

/-- The graph flux ignores exactly the two null contributions from
critical image and finite terminal graph, without erasing the finite
cut term in the separately integrated ray-by-parts identity. -/
theorem nullArea_flux_drop_null_images (μ : Measure E) (F : E → E)
    {Dcut Dcrit A : Set E}
    (hCut : μ (F '' Dcut) = 0) (hCrit : μ (F '' Dcrit) = 0) (w : E → ℝ) :
    μ.restrict (A ∪ F '' Dcut ∪ F '' Dcrit) = μ.restrict A ∧
    (∫ x in A ∪ F '' Dcut ∪ F '' Dcrit, w x ∂μ) = ∫ x in A, w x ∂μ := by
  have ht : ∀ᵐ x ∂μ, x ∉ F '' Dcut := by
    rw [ae_iff,show {x | ¬ x ∉ F '' Dcut} = F '' Dcut by ext x; simp only [mem_ofPred_eq,not_not]]
    exact hCut
  have hc : ∀ᵐ x ∂μ, x ∉ F '' Dcrit := by
    rw [ae_iff,show {x | ¬ x ∉ F '' Dcrit} = F '' Dcrit by ext x; simp only [mem_ofPred_eq,not_not]]
    exact hCrit
  have he : (A ∪ F '' Dcut ∪ F '' Dcrit) =ᵐ[μ] A := by
    filter_upwards [ht,hc] with x hx hy
    simp [hx,hy]
  have hh := Measure.restrict_congr_set he
  exact ⟨hh,congrArg (fun ν : Measure E => ∫ x, w x ∂ν) hh⟩

end EMClassification
#print axioms EMClassification.nullArea_flux_drop_null_images
